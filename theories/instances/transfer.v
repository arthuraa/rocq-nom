From Coq Require Import Ascii String.

From HB Require Import structures.

From mathcomp Require Import ssreflect ssrfun.

From deriving Require Import deriving.

From extructures Require Import ord fset fmap ffun fperm.

From nominal Require Import axioms name structures.
From nominal.instances Require Import function.
From nominal.support Require Import basic function.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

HB.factory Record InjIsNominal S of Renaming S := {
  T : nominalType;
  f : S -> T;
  f_eqv : Equivariant f;
  f_inj : injective f;
}.

HB.builders Context S & InjIsNominal S.

Open Scope fset_scope.
Open Scope fperm_scope.

Implicit Types (s : {fperm name}) (x : S).

Lemma nominalP (x : S) : exists N, finsupp x N.
Proof.
have [N NP] := nominalP (f x); exists N.
have ? := f_eqv; rewrite finsupp_eqv_inj // in NP; exact: f_inj.
Qed.

HB.instance Definition _ := Renaming_isNominal.Build S nominalP.

HB.end.

HB.factory Record CanIsNominal S of Renaming S := {
  T : nominalType;
  f : T -> S;
  g : S -> T;
  f_eqv : Equivariant f;
  gK : cancel g f;
}.

HB.builders Context S & CanIsNominal S.

Lemma nominalP (x : S) : exists N, finsupp x N.
Proof.
have [N NP] := nominalP (g x); exists N; rewrite -[x]gK.
exact: (app_finsupp_eqv f_eqv).
Qed.

HB.instance Definition _ := Renaming_isNominal.Build S nominalP.

HB.end.

HB.factory Record BijIsRenaming S := {
  T : renamingType;
  f : T -> S;
  g : S -> T;
  fK : cancel f g;
  gK : cancel g f;
}.

HB.builders Context S & BijIsRenaming S.

Open Scope fset_scope.
Open Scope fperm_scope.

Implicit Types (s : {fperm name}) (x : S).

HB.instance Definition _ :=
  hasRenaming.Build S (fun s x => f (rename s (g x))).

Lemma rename1 : ren_left_id S.
Proof. by move=> x; rewrite /rename /= rename1 gK. Qed.

Lemma renameA : ren_associative S.
Proof. by move=> s1 s2 x; rewrite /rename /= fK renameA. Qed.

HB.instance Definition _ :=
  isRenaming.Build S rename1 renameA.

HB.end.
