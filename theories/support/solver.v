From HB Require Import structures.

From mathcomp Require Import
  ssreflect ssrfun ssrbool ssrnat eqtype seq choice fintype tuple bigop
  generic_quotient.

From deriving Require Import deriving.

From extructures Require Import ord fset fmap ffun fperm.

From nominal Require Import axioms name structures.
From nominal.instances Require Import trivial function prod.
From nominal.support Require Import basic function.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Module CommonSupport.

Section Defs.

Open Scope fset_scope.
Open Scope fperm_scope.

Record fs_like : Type := FsLike {
  flval :> {fset name} -> Prop;
  flvalS : forall N1 N2 : {fset name}, N1 :<=: N2 -> flval N1 -> flval N2;
  flval_ex : exists N, flval N;
}.

Definition mk (T : nominalType) (x : T) :=
  @FsLike (finsupp x) (@finsuppS _ x) (nominalP x).

Definition fs_like_True :=
  @FsLike (fun _ => True) (fun _ _ _ H => H) ltac:(by exists fset0).

Definition fs_like_and_def (P Q : fs_like) N := P N /\ Q N.

Lemma fs_like_and_subproof1 P Q N1 N2 :
  N1 :<=: N2 -> fs_like_and_def P Q N1 -> fs_like_and_def P Q N2.
Proof. move=> N1N2 [H1 H2]; split; exact: (flvalS N1N2). Qed.

Lemma fs_like_and_subproof2 P Q : exists N, fs_like_and_def P Q N.
Proof.
have [N1 PN1] := flval_ex P; have [N2 QN2] := flval_ex Q.
exists (N1 :|: N2); split.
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

End Defs.

End CommonSupport.

Definition BLOCK := True.

Ltac destruct_ands H :=
  simpl in H;
  repeat lazymatch type of H with
  | _ /\ _ => destruct H as [? H]
  | True => clear H
  end.

Ltac collect_finsupps_aux Ps k :=
  lazymatch goal with
  | [ |- BLOCK -> _ ] =>
      intros _;
      let N := fresh "N" in
      let NP := fresh "NP" in
      destruct (CommonSupport.find Ps) as [N NP];
      destruct_ands NP;
      k N
  | [ |- forall x : ?T, _ ] =>
      let x := fresh "x" in
      intros x;
      first [
          let Ps' := constr:(CommonSupport.mk x :: Ps) in
          first [ collect_finsupps_aux Ps' | fail 2 ]
        | collect_finsupps_aux Ps ]
  end.

Ltac collect_finsupps k :=
  generalize (I : BLOCK);
  repeat match goal with
  | [ H : _ |- _ ] => revert H
  end;
  collect_finsupps_aux constr:(Nil CommonSupport.fs_like) k.

Ltac maybe_solve flag t :=
  tryif (guard flag = 1) then solve [t]
  else first [t | shelve].

Ltac simpl_rename_eq_fun strict :=
  lazymatch goal with
  | [ |- rename ?s (fun _ => _) = (fun _ => _) ] =>
      let x := fresh "x" in
      apply: funER;
      intros x;
      simpl;
      simpl_rename_eq strict
  end

with simpl_rename_eq_app strict :=
  lazymatch goal with
  | [ |- rename ?s (?f ?x) = ?f' ?x' ] =>
      rewrite -[LHS]rename_funE;
      let Ef := fresh "Ef" in
      let Ex := fresh "Ex" in
      assert (rename s f = f') as Ef;
      [maybe_solve strict ltac:(simpl_rename_eq strict)|];
      assert (rename s x = x') as Ex;
      [maybe_solve strict ltac:(simpl_rename_eq strict)|];
      rewrite 1?Ef 1?Ex;
      maybe_solve strict reflexivity
  end

with simpl_rename_eq_match strict :=
  lazymatch goal with
  | [ |- rename ?s (match ?x with _ => _ end) =
         match ?y with _ => _ end ] =>
      let Ex := fresh "Ex" in
      assert (rename s x = y) as Ex;
      [maybe_solve strict ltac:(simpl_rename_eq strict)|];
      rewrite -[in RHS]Ex; clear Ex; destruct x; simpl;
      maybe_solve strict ltac:(simpl_rename_eq strict)
  end

with simpl_rename_eq_eqvar strict :=
  lazymatch goal with
  | [ |- rename ?s ?x = ?x :> ?T ] => apply (@rename0 _ x s _)
  end

with simpl_rename_eq strict :=
  simpl;
  (reflexivity || assumption || exact: renameT ||
  lazymatch goal with
  | [ x  : ?T,
      Nx : finsupp ?x ?N,
      s_N : is_true (supp ?s :#: ?N)%fset
      |- rename ?s ?x = ?x ] =>
      exact (Nx s s_N)
  | [ |- rename _ _ = rename _ _ ] =>
      fail 1 "Cannot handle equality between two renamings"
  | [ |- rename ?s ?f = ?g :> ?T ] =>
      first [
          simpl_rename_eq_eqvar strict
        | simpl_rename_eq_app strict
        | simpl_rename_eq_fun strict
        | simpl_rename_eq_match strict
        ]
  | [ |- _ = rename _ _ ] => symmetry
  end).

Ltac solve_rename_eq := simpl_rename_eq ltac:(1).

Ltac simpl_finsupp strict :=
  collect_finsupps ltac:(fun N =>
    match goal with
    | [ |- exists N', finsupp ?x N' ] =>
        let s := fresh "s" in
        let s_N := fresh "s_N" in
        exists N; intros s s_N; simpl_rename_eq strict
    end
  ).

Ltac solve_finsupp := simpl_finsupp ltac:(1).

Ltac simpl_equivariant strict :=
  let s := fresh "s" in
  let s_N := fresh "s_N" in
  intros s s_N;
  simpl_rename_eq strict.

Ltac solve_equivariant := simpl_equivariant ltac:(1).

Module Solver.

Lemma start {T : renamingType} (x : T) N :
  finsupp (fun _ : unit => x) N ->
  finsupp x N.
Proof.
move=> fs s dis; move/(_ s dis) in fs.
by rewrite -[x]/((fun=> x) tt) -rename_funE fs.
Qed.

Lemma const_fs {T S : renamingType} (x : S) N :
  finsupp x N ->
  finsupp (fun _ : T => x) N.
Proof.
by move=> fs s dis; apply/funER => _; rewrite fs.
Qed.

Lemma curry_fs {T S R : renamingType} (f : T -> S -> R) N :
  finsupp (fun p => f p.1 p.2) N ->
  finsupp f N.
Proof.
move=> fs s dis; apply/funER=> x; apply/funER=> y.
by rewrite -[f x y]/((fun p => f p.1 p.2) (x, y)) -rename_funE fs.
Qed.

Lemma app_fs {T S R : renamingType} (f : T -> S -> R) (g : T -> S) N :
  finsupp (fun x => f x) N ->
  finsupp g N ->
  finsupp (fun x => f x (g x)) N.
Proof.
move=> fs_f fs_g s dis; apply/funER=> x.
by rewrite -!rename_funE fs_f // fs_g //.
Qed.

Lemma id_fs {T : renamingType} N : finsupp (fun x : T => x) N.
Proof. by move=> s _; apply/funER. Qed.

Lemma eqvar_fs {T S : renamingType} (x : S) N :
  Equivariant x ->
  finsupp (fun _ : T => x) N.
Proof.
move=> eqv_x; apply: const_fs.
by apply: finsuppS eqv_x; rewrite fsub0set.
Qed.

End Solver.

Ltac ensure_fun :=
  lazymatch goal with
  | [ |- finsupp (fun _ : _ => _) _ ] => idtac
  | [ |- finsupp _ _ ] => apply: Solver.start
  end.

Ltac solve_finsupp' :=
  ensure_fun;
  repeat (simpl; lazymatch goal with
  | [ H : finsupp ?x ?N |- finsupp (fun _ => ?x) ?N ] =>
      exact (Solver.const_fs H)
  | [ |- finsupp (fun x => x) ?N ] =>
      apply Solver.id_fs
  | [ |- finsupp (fun x y => _) ?N ] =>
      apply Solver.curry_fs
  | [ |- finsupp (fun _ : ?T => ?X) ?N ] =>
      apply (Solver.eqvar_fs _)
  | [ |- finsupp (fun x : ?T => ?F ?X) ?N ] =>
    let F := constr:(fun x : T => F) in
    let X := constr:(fun x : T => X) in
    apply (@Solver.app_fs _ _ _ F X N)
  end).

Ltac solve_equivariant' :=
  match goal with
  | [ |- Equivariant ?x ] => rewrite /Equivariant; solve_finsupp'
  end.
