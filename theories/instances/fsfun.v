From Stdlib Require Import Ascii String.

From HB Require Import structures.

From mathcomp Require Import
  ssreflect ssrfun ssrbool ssrnat eqtype seq choice fintype tuple bigop
  generic_quotient.

From deriving Require Import deriving.

From extructures Require Import ord fset fmap ffun fperm.

From nominal Require Import axioms name structures.
From nominal.instances Require Import function.
From nominal.support Require Import basic function infer.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section FSFun.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Variables (T S : renamingType).
Implicit Types (x y z : T) (f : T -> S).

Record fsfun := FSFun {
  fsfun_val :> T -> S;
  fsfunP : HasFinSupp fsfun_val;
}.
Implicit Types (fs_f : fsfun).

Lemma fsfun_val_inj : injective fsfun_val.
Proof.
case=> [f fP] [g gP] /= e_fg; rewrite e_fg in fP gP *.
by rewrite (PropI fP gP).
Qed.

Lemma rename_fsfun_subproof s fs_f :
  exists N, supp (rename s (fsfun_val fs_f)) N.
Proof.
case: fs_f => [f [N fs]]; exists (s @` N); exact: supp_rename.
Qed.

Definition rename_fsfun s fs_f :=
  FSFun (rename_fsfun_subproof s fs_f).

HB.instance Definition _ := hasRenaming.Build fsfun rename_fsfun.

Lemma rename_fsfunA : ren_associative fsfun.
Proof.
move=> s1 s2 f; apply: fsfun_val_inj => /=; exact: renameA.
Qed.

Lemma rename_fsfun_nominalP fs_f : exists N, supp fs_f N.
Proof.
case: fs_f => [f [N fs]]; exists N => s dis; apply: fsfun_val_inj => /=.
exact: fs dis.
Qed.

#[hnf]
HB.instance Definition _ :=
  isNominal.Build fsfun rename_fsfunA rename_fsfun_nominalP.

#[global]
Instance fsfun_val_eqvar : Equivariant fsfun_val.
Proof. solve_equivariant. Qed.

Lemma rename_fsfunE s fs_f x : rename s fs_f (rename s x) = rename s (fs_f x).
Proof. exact: rename_funE. Qed.

#[global]
Instance fsfun_eqvar (f : T -> S) (fsf : HasFinSupp f) :
  Equivariant f -> Equivariant (FSFun fsf).
Proof.
move=> eqf; apply: (app_supp_eqv_inj (f := fsfun_val)) => //.
exact: fsfun_val_inj.
Qed.

End FSFun.

Notation "T -[fs]-> S" := (fsfun T%type S%type)
  (at level 99, S at level 200, right associativity) : type_scope.

(** * Equivariant functions

    [T -[eq]-> S] is the type of equivariant functions from [T] to [S].  It is
    a trivial nominal type, and it coerces to [T -[fs]-> S]. *)

Record eqfun (T S : renamingType) := EqFun {
  eqfun_val : T -> S;
  eqfunP : Equivariant eqfun_val;
}.

Arguments EqFun {T S} [eqfun_val] eqfunP.

Notation "T -[eq]-> S" := (eqfun T%type S%type)
  (at level 99, S at level 200, right associativity) : type_scope.

HB.instance Definition _ (T S : renamingType) :=
  isTrivialNominal.Build (T -[eq]-> S).

Section EqFun.

Variables (T S : renamingType).
Implicit Types (f : T -[eq]-> S).

Lemma eqfun_val_inj : injective (@eqfun_val T S).
Proof.
case=> [f fP] [g gP] /= e_fg; rewrite e_fg in fP gP *.
by rewrite (PropI fP gP).
Qed.

Definition eqfun_fsfun f : T -[fs]-> S :=
  FSFun (eqvar_hasfinsupp (eqfunP f)).

Lemma eqfun_fsfun_inj : injective eqfun_fsfun.
Proof.
move=> f g /(congr1 (@fsfun_val _ _)) /= e; exact: eqfun_val_inj.
Qed.

End EqFun.

Coercion eqfun_fsfun : eqfun >-> fsfun.

#[global]
Instance eqfun_fsfun_eqvar (T S : renamingType) :
  Equivariant (@eqfun_fsfun T S).
Proof.
apply/eqvarIf => s f; rewrite renameT; apply: fsfun_val_inj => /=.
exact: rename0 (eqfunP f).
Qed.

#[global]
Instance eqfun_eqvar (T S : renamingType) (f : T -[eq]-> S) :
  Equivariant (eqfun_fsfun f).
Proof.
apply: eqvarI => s; apply: fsfun_val_inj => /=; exact: rename0 (eqfunP f).
Qed.

(** * Inference support *)

#[export]
Instance fsfun_val_eqvar_inj (T S : renamingType) :
  EqvarInj (@fsfun_val T S).
Proof. split; [exact: fsfun_val_inj|exact: fsfun_val_eqvar]. Qed.

(** ** Notations for finitely supported and equivariant functions *)

(** These constructors use the expected type to infer the type of the
    function, so that the types of binders in [fun[fs] x => e] can be inferred
    from the context. *)

Definition mkfsfun (T S : renamingType) (f : T -> S) (fsf : HasFinSupp f) :
  T -[fs]-> S :=
  FSFun fsf.

Arguments mkfsfun {T S} & f {fsf}.

Lemma mkfsfun_irrel (T S : renamingType) (f : T -> S) (p q : HasFinSupp f) :
  @mkfsfun T S f p = @mkfsfun T S f q.
Proof. by rewrite (PropI p q). Qed.

Definition mkeqfun (T S : renamingType) (f : T -> S) (eqf : Equivariant f) :
  T -[eq]-> S :=
  EqFun eqf.

Arguments mkeqfun {T S} & f {eqf}.

Notation "'fun[fs]' x .. y => e" :=
  (@mkfsfun _ _ (fun x => .. (@mkfsfun _ _ (fun y => e) _) ..) _)
  (at level 200, x binder, y binder, right associativity).

Notation "'fun[eq]' x => e" :=
  (@mkeqfun _ _ (fun x => e) _)
  (at level 200, x binder, right associativity).
