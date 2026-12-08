From HB Require Import structures.

From mathcomp Require Import
  ssreflect ssrfun ssrbool ssrnat eqtype seq choice fintype tuple bigop
  generic_quotient.

From extructures Require Import ord fset fmap ffun fperm.

From nominal Require Import axioms name structures.
From nominal.instances Require Import trivial function.
From nominal.support Require Import basic function.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(** * Inference of equivariance and finite support

This file automates proofs of the three judgements used to reason about
renamings:

- [Equivariant x]: [x] is fixed by every renaming;
- [HasFinSupp x]: [x] has some finite support;
- [supp x N]: [x] is supported by [N].

The approach mirrors how Iris infers non-expansiveness.  At the core there is
an engine, [rename_eq], that proves equations of the form

  rename s t = t'

by structural decomposition of [t] and [t'] (similar to [f_equiv] in Iris).
Each judgement above can be reduced to such an equation: [Equivariant x] means
that [rename s x = x] for every [s], and [supp x N] means that [rename s x = x]
for every [s] whose support is disjoint from [N].

Before decomposing a goal, the engine simplifies the arguments of [rename] on
both sides with [simpl].  It then uses the following rules, tried in order.
The structural rules commit once they apply: if one of the subgoals they
generate cannot be solved, the engine fails (or, in non-strict mode, leaves
the subgoal to the user) instead of trying other rules.

1. Leaves: [rename s t = rename s t]; a hypothesis [rename s t = t'];
   [rename s (rename s^-1 t) = t] and [rename s^-1 (rename s t) = t]; a
   hypothesis [supp t N] together with [finsupp s `#` N'], where [N] is
   contained in [N']; [finsupp s `#` N'] where [names t] is contained in [N'];
   [t] of a trivial type (this includes functions between trivial types, such
   as [leq]).  Sets of names are compared syntactically when checking
   containment, after rewriting [N'] with the equations in the
   [nominal_names] rewrite database (e.g. [names_pair]), which can be
   extended with [Hint Rewrite].
2. [rename s (fun x => e) = g]: introduce [x] and prove
   [rename s e = g (rename s x)].
3. [rename s (match x with ... end) = ...]: if [x] is a variable, case on
   [x].  Otherwise, if the right-hand side is [match y with ... end], prove
   [rename s x = y] and then case on [x].
4. Constructors: if [rename s (C x1 .. xn)] computes to
   [C (rename s x1) .. (rename s xn)], compare the arguments of the
   constructors.  Partially applied constructors are eta-expanded, unless they
   have an [Equivariant] instance.  This allows proving that constructors are
   equivariant.
5. [rename s (f x) = f' x'], when [x] has a renaming type: if both sides
   are syntactically equal and [Equivariant (f x)] can be found by typeclass
   inference, use it (this handles partial applications such as [g true],
   where [g] itself is not equivariant); otherwise prove [rename s f = f']
   and [rename s x = x'].
6. [rename s t = t] when [Equivariant t] can be found by typeclass
   inference.  This handles constants (and constants applied to types, such as
   [@map T S]).
7. [rename s t = t'] when [t] has a type with an injective, equivariant
   projection [p] (an [EqvarInj] instance, e.g. [fsfun_val] or [val]): prove
   [rename s (p t) = p t'], after simplifying [p t] and [p t'].  This handles
   constructors that carry proofs, such as [FSFun f fsf].
8. Otherwise, unfold the head constant of [t] and [t'] and continue.  Thus,
   definitions without [Equivariant] instances are unfolded automatically.
   Recursive definitions cannot be handled this way; they need an
   [Equivariant] instance, proved for example by induction followed by
   [solve_rename_eq] (cf. [iter_eqvar] or [pmap_eqvar]).

User-facing tactics:

- [solve_rename_eq], [solve_equivariant], [solve_supp]: solve the goal
  completely or fail.
- [simpl_rename_eq], [simpl_equivariant], [simpl_supp]: decompose the goal as
  far as possible, leaving the leaves that could not be solved as new goals.
- [debug_rename_eq], [debug_equivariant], [debug_supp]: like the [solve_]
  variants, but print the rules that are applied.

[solve_equivariant] first introduces any hypotheses in the goal, so it can
prove conditional instances such as [Equivariant f -> Equivariant (g f)].

[solve_supp] proves [HasFinSupp t] (or [exists N, supp t N]) by first finding
a common support [N] for all variables in the context (variables of nominal
types, and hypotheses [HasFinSupp x] and [supp x N]).

Typeclass inference calls [solve_equivariant] and [solve_supp] on goals
[Equivariant (fun _ => _)] and [HasFinSupp (fun _ => _)].  This allows
finitely supported functions to be written using the following notations,
defined in [nominal.instances.fsfun]:

- [fun[fs] x .. y => e] has type [T -[fs]-> S] (curried, if there are
  several binders); the proof of finite support is inferred.
- [fun[eq] x => e] has type [T -[eq]-> S], the type of equivariant
  functions, which coerces to [T -[fs]-> S].  The equivariance of the
  coercion is inferred by typeclass search (cf. [eqfun_eqvar]).

Each occurrence of [fun[fs] x => e] carries its own proof of finite support,
so two copies of the same function, for example one in a lemma statement and
one written in a proof, need not be convertible.  Thus, instead of proving
[supp g N] for a local copy [g] of a function and rewriting with
[maprE fsg], let the lemma pick the function from the goal and prove its
support as a side condition:

  rewrite (maprE (Af := N)); first by solve_supp.

which leaves the disjointness condition and the rewritten goal.
Alternatively, name the function from the goal with
[set g := (X in mapr X)] before proving [supp g N].  [mkfsfun_irrel] can be
used to replace one support proof by another. *)

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

(** ** Lemmas used by the engine *)

Lemma rename_app (T S : renamingType) s (f : T -> S) x f' x' :
  rename s f = f' -> rename s x = x' -> rename s (f x) = f' x'.
Proof. by move=> <- <-; rewrite rename_funE. Qed.

(** Injective equivariant projections.  These allow the engine to reason about
    values of a type by reasoning about their projections. *)

Class EqvarInj (T S : renamingType) (p : T -> S) := {
  eqvar_inj_inj : injective p;
  eqvar_inj_eqvar : Equivariant p;
}.

Arguments eqvar_inj_inj {T S} p {_}.
Arguments eqvar_inj_eqvar {T S} p {_}.

Lemma rename_eqvar_inj (T S : renamingType) (p : T -> S) `{EqvarInj T S p}
  s x y : rename s (p x) = p y -> rename s x = y.
Proof.
move=> e; apply: (eqvar_inj_inj p).
by rewrite -e (rename_funEV (eqvar_inj_eqvar p)).
Qed.

(** ** Instances relating the judgements *)

Lemma eqvar_hasfinsupp (T : renamingType) (x : T) :
  Equivariant x -> HasFinSupp x.
Proof. by move=> ?; exists fset0. Qed.

#[export]
Instance nominal_hasfinsupp (T : nominalType) (x : T) : HasFinSupp x.
Proof. exact: nominalP. Qed.

(** ** Finding a common support for the variables in the context *)

Module CommonSupport.

Record fs_like : Type := FsLike {
  flval :> {fset name} -> Prop;
  flvalS : forall N1 N2 : {fset name}, N1 `<=` N2 -> flval N1 -> flval N2;
  flval_ex : exists N, flval N;
}.

Definition of_has (T : renamingType) (x : T) (H : HasFinSupp x) :=
  @FsLike (supp x) (@suppS _ x) H.

Definition of_nominal (T : nominalType) (x : T) :=
  @of_has T x (nominalP x).

Definition of_supp (T : renamingType) (x : T) N (H : supp x N) :=
  @of_has T x (ex_intro _ N H).

Definition fs_like_True :=
  @FsLike (fun _ => True) (fun _ _ _ H => H) (ex_intro _ fset0 I).

Definition fs_like_and_def (P Q : fs_like) N := P N /\ Q N.

Lemma fs_like_and_subproof1 P Q N1 N2 :
  N1 `<=` N2 -> fs_like_and_def P Q N1 -> fs_like_and_def P Q N2.
Proof. move=> N1N2 [H1 H2]; split; exact: (flvalS N1N2). Qed.

Lemma fs_like_and_subproof2 P Q : exists N, fs_like_and_def P Q N.
Proof.
have [N1 PN1] := flval_ex P; have [N2 QN2] := flval_ex Q.
exists (N1 `|` N2); split.
- exact: (flvalS (fsubsetUl N1 N2)).
- exact: (flvalS (fsubsetUr N1 N2)).
Qed.

Definition fs_like_and (P Q : fs_like) :=
  @FsLike (fs_like_and_def P Q)
          (@fs_like_and_subproof1 P Q)
          (@fs_like_and_subproof2 P Q).

Lemma find (Ps : seq fs_like) :
  exists N, foldr and True [seq P N | P : fs_like <- Ps].
Proof.
have [N NP] := flval_ex (foldr fs_like_and fs_like_True Ps).
exists N; elim: Ps => [|P Ps IH] //= in NP *.
by case: NP => ??; split; eauto.
Qed.

Definition BLOCK := True.

End CommonSupport.

Ltac destruct_ands H :=
  simpl in H;
  repeat lazymatch type of H with
  | _ /\ _ => let H' := fresh "fs" in destruct H as [H' H]
  | True => clear H
  end.

(* Return an fs_like for the hypothesis x, if there is one. *)
Ltac fs_like_of x :=
  match constr:(tt) with
  | _ => constr:(Some (CommonSupport.of_nominal x))
  | _ => constr:(Some (@CommonSupport.of_has _ _ x))
  | _ => constr:(Some (@CommonSupport.of_supp _ _ _ x))
  | _ => constr:(@None CommonSupport.fs_like)
  end.

Ltac collect_supps_aux Ps k :=
  lazymatch goal with
  | |- CommonSupport.BLOCK -> _ =>
      intros _;
      let N := fresh "N" in
      let NP := fresh "NP" in
      destruct (CommonSupport.find Ps) as [N NP];
      destruct_ands NP;
      k N
  | |- forall _, _ =>
      intro;
      lazymatch goal with
      | x : _ |- _ =>
          let P := fs_like_of x in
          lazymatch P with
          | Some ?P =>
              (* Only take into account variables that are actually used, so
                 that the proof does not depend on unrelated variables. *)
              lazymatch goal with
              | |- context[x] => collect_supps_aux constr:(P :: Ps) k
              | _ => clear x; collect_supps_aux Ps k
              end
          | None => collect_supps_aux Ps k
          end
      end
  | |- let _ := _ in _ => intro; collect_supps_aux Ps k
  end.

(** [collect_supps k] finds a set of names [N] that supports every variable in
    the context that is used in the goal, adds hypotheses [supp x N] for each
    such variable, and then calls [k N]. *)

Ltac collect_supps k :=
  generalize (I : CommonSupport.BLOCK);
  repeat match goal with
  | H : _ |- _ => revert H
  end;
  collect_supps_aux constr:(@nil CommonSupport.fs_like) k.

(** ** The engine *)

(** Debugging support.  We want to run [idtac "message"] only when tactics are
    called with the debugging flag set to 1, which allows us to use the Ltac
    debugger to jump directly to the place where trace is called.
    Unfortunately, Rocq treats [idtac "message"] specially: it is not possible
    to take ["message"] as a parameter.  Our solution is to write a first class
    tactic that takes the entire tactic [idtac "message"] as a parameter. *)

Ltac trace flag message_tac :=
  tryif (guard flag = 1) then message_tac
  else idtac.

Ltac get_head t :=
  lazymatch t with
  | ?f _ => get_head f
  | _ => t
  end.

(* What to do with a goal that cannot be decomposed further. *)
Ltac rename_eq_stuck strict :=
  tryif (guard strict = 1) then
    lazymatch goal with
    | |- ?G => fail "rename_eq: cannot prove" G
    end
  else idtac.

(* Simplify the arguments of rename on both sides of the goal. *)
Ltac rename_eq_simpl_sides :=
  lazymatch goal with
  | |- @rename ?T ?s ?t = ?t' =>
      let t1 := eval simpl in t in
      let t2 := eval simpl in t' in
      change (@rename T s t1 = t2)
  end.

(* Leaves that do not require further decomposition. *)
(* Prove [A `<=` B], where [A] and [B] are unions of (syntactically equal)
   sets.  The leaves are compared syntactically: trying to unify sets that are
   not syntactically equal, such as [names (domm m)] and [names m], can take
   seconds, because Rocq tries to compute both sides.  To compensate,
   [supp_with] simplifies [N] in the hypothesis [finsupp s `#` N] (cf.
   [simpl_names]). *)
Ltac solve_fsubset :=
  lazymatch goal with
  | |- is_true (_ `|` _ `<=` _) =>
      rewrite fsubUset; apply/andP; split; solve_fsubset
  | |- is_true (?A `<=` ?B) =>
      first [ constr_eq A B; exact (fsubset_refl A)
            | lazymatch A with fset0 => exact (fsub0set B) end
            | lazymatch B with
              | _ `|` _ =>
                  apply: fsubsetU; apply/orP;
                  first [left; solve_fsubset | right; solve_fsubset]
              end ]
  end.

(* Prove [finsupp s `#` N] from a hypothesis [finsupp s `#` M] with
   [N `<=` M]. *)
Ltac solve_supp_disjoint :=
  match goal with
  | H : is_true (finsupp ?s `#` ?M) |- is_true (finsupp ?s `#` ?N) =>
      first [ constr_eq M N; exact H
            | apply: fdisjointSr H; solve_fsubset ]
  end.

Ltac rename_eq_leaf :=
  lazymatch goal with
  | |- @rename ?T ?s ?t = ?t' =>
      first [
          lazymatch t' with @rename _ s ?u => unify t u; reflexivity end
        | match goal with H : @rename _ s _ = _ |- _ => exact H end
        | lazymatch t with
          | @rename _ (s^-1)%fperm ?u => unify u t'; exact (renameKV s u)
          end
        | lazymatch s with
          | (?s'^-1)%fperm =>
              lazymatch t with
              | @rename _ s' ?u => unify u t'; exact (renameK s' u)
              end
          end
        | lazymatch t' with
          | t =>
              first [
                  match goal with
                  | Nt : supp t ?N |- _ => apply Nt; solve_supp_disjoint
                  end
                | apply (@supp_names _ t); solve_supp_disjoint
                | exact (renameT s t) ]
          end ]
  end.

Ltac rename_eq strict debug :=
  trace debug ltac:(idtac "rename_eq");
  lazymatch goal with
  | |- @rename ?T ?s ?t = ?t' =>
      tryif rename_eq_leaf then idtac
      else lazymatch t with
      | fun _ => _ => rename_eq_fun strict debug
      | match ?x with _ => _ end =>
          tryif is_var x then rename_eq_case strict debug x
          else rename_eq_simpl strict debug
      | _ => rename_eq_simpl strict debug
      end
  | |- _ = @rename _ _ _ =>
      symmetry; rename_eq strict debug
  | _ => rename_eq_stuck strict
  end

(* Simplify both sides before decomposing the goal further. *)
with rename_eq_simpl strict debug :=
  rename_eq_simpl_sides;
  lazymatch goal with
  | |- @rename ?T ?s ?t = ?t' =>
      tryif rename_eq_leaf then idtac
      else rename_eq_step strict debug T s t t'
  end

with rename_eq_fun strict debug :=
  trace debug ltac:(idtac "rename_eq: fun");
  apply: funER;
  intro; cbv beta;
  rename_eq strict debug

(* Case analysis on a variable x.  Since x is replaced on both sides of the
   goal, this works even if the right-hand side was simplified differently. *)
with rename_eq_case strict debug x :=
  trace debug ltac:(idtac "rename_eq: case");
  destruct x;
  rename_eq_simpl strict debug

with rename_eq_step strict debug T s t t' :=
  lazymatch t with
  | fun _ => _ => rename_eq_fun strict debug
  | match ?x with _ => _ end =>
      trace debug ltac:(idtac "rename_eq: match");
      lazymatch t' with
      | match ?y with _ => _ end =>
          lazymatch y with
          | rename s x =>
              destruct x;
              rename_eq_simpl strict debug
          | _ =>
              (* The remaining tactics must only run on the second goal: in
                 non-strict mode, the first one may leave subgoals that do not
                 have Ex in their context. *)
              let Ex := fresh "Ex" in
              assert (Ex : rename s x = y);
              [ rename_eq strict debug
              | rewrite <- Ex; clear Ex;
                destruct x;
                rename_eq_simpl strict debug ]
          end
      | _ => rename_eq_stuck strict
      end
  | _ =>
      let h := get_head t in
      tryif is_constructor h then
        lazymatch type of t with
        | forall _, _ =>
            (* A partially applied constructor.  Use an Equivariant instance
               if there is one; otherwise, eta-expand and compute. *)
            first [
                unify t t';
                notypeclasses refine (@rename0 _ s t _);
                solve [typeclasses eauto]
              | rename_eq_ctor_eta strict debug s
              | rename_eq_app_or_atom strict debug T s t t' ]
        | _ =>
            first [
                rename_eq_ctor strict debug T s t t'
              | rename_eq_app_or_atom strict debug T s t t' ]
        end
      else rename_eq_app_or_atom strict debug T s t t'
  end

(* Renaming often computes on constructors, as in
   rename s (Some x) = Some (rename s x).  If so, compare the arguments of the
   constructors.  This allows us to prove that constructors are equivariant.
   Fails if renaming does not compute. *)
with rename_eq_ctor strict debug T s t t' :=
  let l := constr:(@rename T s t) in
  let l' := eval simpl in l in
  tryif constr_eq l l' then
    solve [reflexivity];
    trace debug ltac:(idtac "rename_eq: constructor (conversion)")
  else (
    trace debug ltac:(idtac "rename_eq: constructor");
    change (l' = t');
    f_equal;
    rename_eq strict debug)

(* Eta-expand a partially applied constructor until it is fully applied,
   then compute. *)
with rename_eq_ctor_eta strict debug s :=
  apply: funER;
  trace debug ltac:(idtac "rename_eq: constructor (eta)");
  intro; cbv beta;
  lazymatch goal with
  | |- @rename ?T' _ ?u = ?u' =>
      lazymatch type of u with
      | forall _, _ => rename_eq_ctor_eta strict debug s
      | _ => rename_eq_ctor strict debug T' s u u'
      end
  end

with rename_eq_app_or_atom strict debug T s t t' :=
  (* If both sides are the same application, look for an Equivariant
     instance for the whole term before splitting it.  This handles partial
     applications that are equivariant even though the function is not, such
     as [f true] for some [f : bool -> T -> S]. *)
  tryif (lazymatch t with
         | _ _ =>
             constr_eq t t';
             notypeclasses refine (@rename0 _ s t _);
             solve [typeclasses eauto]
         end)
  then trace debug ltac:(idtac "rename_eq: equivariant (application)")
  else rename_eq_app_split strict debug T s t t'

with rename_eq_app_split strict debug T s t t' :=
      (* Elaborate rename_app only once: it can be expensive, since it
         unifies the renaming structures of the domain and codomain of f. *)
      tryif
        (lazymatch t with ?f ?x =>
         lazymatch t' with ?f' ?x' =>
         refine (@rename_app _ _ s f x f' x' _ _)
         end end)
      then
        [> trace debug ltac:(idtac "rename_eq: app"); rename_eq strict debug
        | rename_eq strict debug ]
      else first [
          (* t is an atom, or a constant applied to arguments that we cannot
             rename, such as types; comparing t and t' is cheap. *)
          unify t t';
          first [
              trace debug ltac:(idtac "rename_eq: equivariant");
              notypeclasses refine (@rename0 _ s t _);
              solve [typeclasses eauto]
            | exact (renameT s t) ]
        | rename_eq_inj strict debug T s t t'
        | rename_eq_red strict debug T s t t'
        | (* E.g. a variable x of a product type, where the right-hand side
             was simplified to (rename s x.1, rename s x.2). *)
          is_var t; reflexivity
        | fail 1 ] || rename_eq_stuck strict

with rename_eq_inj strict debug T s t t' :=
  refine (@rename_eqvar_inj _ _ _ _ s t t' _);
  lazymatch goal with
  | |- @rename _ _ (?p ?t0) = _ =>
      let t1 := eval simpl in (p t0) in
      (* Make sure that we are making progress *)
      lazymatch t1 with
      | p t0 => fail
      | _ => idtac
      end
  end;
  trace debug ltac:(idtac "rename_eq: injective projection");
  rename_eq_simpl_sides;
  rename_eq strict debug

with rename_eq_red strict debug T s t t' :=
  let t1 := eval red in t in
  (* Do not unfold recursive definitions, since that would not help. *)
  let h1 := get_head t1 in
  tryif is_fix h1 then fail else idtac;
  let t2 := match constr:(tt) with
            | _ => eval red in t'
            | _ => t'
            end in
  trace debug ltac:(idtac "rename_eq: unfold");
  change (@rename T s t1 = t2);
  rename_eq strict debug.

Ltac solve_rename_eq := rename_eq ltac:(1) ltac:(0).
Ltac simpl_rename_eq := rename_eq ltac:(0) ltac:(0).
Ltac debug_rename_eq := rename_eq ltac:(1) ltac:(1).

Ltac equivariant_with strict debug :=
  (* Introduce hypotheses, as in Equivariant f -> Equivariant (g f). *)
  repeat lazymatch goal with
  | |- Equivariant _ => fail
  | |- forall _, _ => intro
  end;
  lazymatch goal with
  | |- Equivariant _ =>
      let s := fresh "s" in
      intros s _;
      rename_eq strict debug
  end.

Ltac solve_equivariant := equivariant_with ltac:(1) ltac:(0).
Ltac simpl_equivariant := equivariant_with ltac:(0) ltac:(0).
Ltac debug_equivariant := equivariant_with ltac:(1) ltac:(1).

(* Rewrite a set of names with the equations in the [nominal_names] rewrite
   database, e.g. [names (x, y) = names x `|` names y], so that the syntactic
   comparisons in [solve_fsubset] can see their components. *)
Create Rewrite HintDb nominal_names.

Ltac simpl_names H := try autorewrite with nominal_names in H.

Ltac supp_with strict debug :=
  let s := fresh "s" in
  let s_N := fresh "s_N" in
  lazymatch goal with
  | |- supp _ _ =>
      intros s s_N; simpl_names s_N; rename_eq strict debug
  | _ =>
      collect_supps ltac:(fun N =>
        try rewrite /HasFinSupp;
        lazymatch goal with
        | |- exists N', supp _ N' =>
            exists N; intros s s_N; rename_eq strict debug
        end)
  end.

Ltac solve_supp := supp_with ltac:(1) ltac:(0).
Ltac simpl_supp := supp_with ltac:(0) ltac:(0).
Ltac debug_supp := supp_with ltac:(1) ltac:(1).

(** ** Typeclass inference *)

#[export]
Hint Extern 10 (Equivariant (fun _ => _)) =>
  solve_equivariant : typeclass_instances.

#[export]
Hint Extern 10 (HasFinSupp (fun _ => _)) =>
  solve_supp : typeclass_instances.
