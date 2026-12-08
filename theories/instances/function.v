From Stdlib Require Import Ascii String.

From HB Require Import structures.

From mathcomp Require Import
  ssreflect ssrfun ssrbool ssrnat eqtype seq choice fintype tuple bigop
  generic_quotient.

From deriving Require Import deriving.

From extructures Require Import ord fset fmap ffun fperm.

From nominal Require Import axioms name structures.
From nominal.instances Require Import trivial.
From nominal.support Require Import basic.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section RenameFunction.

Variables T S : renamingType.

Implicit Types (s : {fperm name}) (x y : T) (f : T -> S).

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

HB.instance Definition _ :=
  hasRenaming.Build (T -> S) (fun s f x => rename s (f (rename s^-1 x))).

Lemma rename_funE s f x : rename s f (rename s x) = rename s (f x).
Proof. by rewrite -{2}[x](renameK s). Qed.

Lemma funER s (f g : T -> S) :
  (forall x, rename s (f x) = g (rename s x)) ->
  rename s f = g.
Proof.
move=> efg; apply: funE => x.
by rewrite -[x](renameKV s) rename_funE efg.
Qed.

Lemma rename_fun1 : ren_left_id (T -> S).
Proof. by move=> f; apply: funER => x; rewrite !rename1. Qed.

Lemma rename_funA : ren_associative (T -> S).
Proof.
move=> s1 s2 f; apply: funE => x.
rewrite -[in LHS](renameKV s1 x) rename_funE.
rewrite -[in LHS](renameKV s2 (rename _ x)) rename_funE.
by rewrite !renameA -fperm_inv_mul.
Qed.

#[hnf]
HB.instance Definition _ :=
  isRenaming.Build (T -> S) rename_fun1 rename_funA.

End RenameFunction.

(** Functions between trivial types, such as [leq : nat -> nat -> bool], form
    a trivial type: renaming fixes them, since it fixes their arguments and
    results. *)

Section TrivialFunction.

Variables T S : trivialNominalType.

Implicit Types (s : {fperm name}) (f : T -> S).

Lemma rename_funT s f : rename s f = f.
Proof. by apply: funER => x; rewrite !renameT. Qed.

Lemma fun_nominalP f : exists N, supp f N.
Proof. by exists fset0 => s _; rewrite rename_funT. Qed.

HB.instance Definition _ := Renaming_isNominal.Build (T -> S) fun_nominalP.

Lemma fun_namesP f : minsupp f fset0.
Proof. by apply: minsupp0 => s _; rewrite rename_funT. Qed.

HB.instance Definition _ :=
  Nominal_isDecNominal.Build (T -> S) fun_namesP.

HB.instance Definition _ := DecNominal_isTrivial.Build (T -> S) rename_funT.

End TrivialFunction.

Lemma eqvarIf (T S : renamingType) (f : T -> S) :
  (forall s x, rename s (f x) = f (rename s x)) ->
  Equivariant f.
Proof.
move=> e; apply/eqvarI=> s; apply/funER=> x; exact: e.
Qed.

Lemma eqvarIf2 (T S R : renamingType) (f : T -> S -> R) :
  (forall s x y, rename s (f x y) = f (rename s x) (rename s y)) ->
  Equivariant f.
Proof.
move=> e; apply/eqvarI=> s; do 2![apply/funER=> ?]; exact: e.
Qed.

Lemma eqvarIf3 (T S R U : renamingType) (f : T -> S -> R -> U) :
  (forall s x y z, rename s (f x y z) =
                     f (rename s x) (rename s y) (rename s z)) ->
  Equivariant f.
Proof.
move=> e; apply/eqvarI=> s; do 3![apply/funER=> ?]; exact: e.
Qed.

Lemma rename_funEV (T S : renamingType) (f : T -> S) :
  Equivariant f ->
  forall s x, rename s (f x) = f (rename s x).
Proof.
move=> f_eqv s x.
by rewrite -rename_funE [rename s f]equivariantP // fdisjoints0.
Qed.

Lemma rename_funEV2 (T S R : renamingType) (f : T -> S -> R) :
  Equivariant f ->
  forall s x y, rename s (f x y) = f (rename s x) (rename s y).
Proof.
move=> f_eqv s x y.
by rewrite -!rename_funE [rename s f]equivariantP // fdisjoints0.
Qed.

Lemma rename_funEV3 (T S R U : renamingType) (f : T -> S -> R -> U) :
  Equivariant f ->
  forall s x y z, rename s (f x y z) =
                    f (rename s x) (rename s y) (rename s z).
Proof.
move=> f_eqv s x y z.
by rewrite -!rename_funE [rename s f]equivariantP // fdisjoints0.
Qed.
