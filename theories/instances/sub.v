From HB Require Import structures.

From mathcomp Require Import
  ssreflect ssrfun ssrbool ssrnat eqtype seq choice fintype tuple bigop
  generic_quotient.

From deriving Require Import deriving.

From extructures Require Import ord fset fmap ffun fperm.

From nominal Require Import axioms name structures.
From nominal.instances Require Import trivial function.
From nominal.support Require Import basic function.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

HB.mixin Record Renaming_isSubRenaming (T : renamingType) (P : pred T) S
    of Renaming S & isSub T P S := {
  val_eqvar : Equivariant (fun x : S => \val x);
}.

#[short(type="subRenamingType")]
HB.structure Definition SubRenaming (T : renamingType) (P : pred T) :=
  {S of Renaming S & isSub T P S & Renaming_isSubRenaming T P S}.

HB.factory Record isSubRenaming (T : renamingType) (P : pred T) S & isSub T P S := {
  pred_eqvar : Equivariant P;
}.

HB.builders Context T P S & isSubRenaming T P S.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Implicit Types (x : T) (s : {fperm name}) (a : S).

Definition sub_rename_def s a := rename s (\val a).

Lemma sub_rename_proof s a : P (sub_rename_def s a).
Proof.
rewrite -[P](rename0 s); last exact: pred_eqvar.
by rewrite (rename_funE s P) valP.
Qed.

HB.instance Definition _ :=
  hasRenaming.Build S
    (fun s a => Sub (sub_rename_def s a) (sub_rename_proof s a)).

Lemma sub_rename1 : ren_left_id S.
Proof. by move=> a; apply: val_inj; rewrite SubK /sub_rename_def rename1. Qed.

Lemma sub_renameA : ren_associative S.
Proof.
move=> s1 s2 a; apply: val_inj.
rewrite !SubK /sub_rename_def -renameA; congr (rename _ _).
by rewrite SubK.
Qed.

HB.instance Definition _ :=
  isRenaming.Build S sub_rename1 sub_renameA.

Lemma val_eqvar : Equivariant (fun a => \val a).
Proof. by apply/eqvarIf=> /= s x; rewrite SubK. Qed.

HB.instance Definition _ :=
  Renaming_isSubRenaming.Build T P S val_eqvar.

HB.end.

Global Existing Instance val_eqvar.

#[short(type="subNominalType")]
HB.structure Definition SubNominal (T : nominalType) (P : pred T) :=
  {S of SubRenaming T P S & Renaming_isNominal S}.

HB.factory Record isSubNominal
   (T : nominalType) (P : pred T)
   S of isSub T P S := {
   pred_eqvar : Equivariant P;
}.

HB.builders Context T P S of isSubNominal T P S.

Open Scope fset_scope.
Open Scope fperm_scope.

Implicit Types (x : T) (a : S) (s : {fperm name}) (N : {fset name}).

HB.instance Definition _ :=
  isSubRenaming.Build T P S pred_eqvar.

Lemma nominalP a : exists N, finsupp a N.
Proof.
have [N NP] := nominalP (\val a); exists N.
exact: app_finsupp_eqv_inj val_inj NP.
Qed.

HB.instance Definition _ :=
  Renaming_isNominal.Build S nominalP.

HB.end.

#[short(type="subDecNominalType")]
HB.structure Definition SubDecNominal (T : nominalType) (P : pred T) :=
  {S of SubNominal T P S & Nominal_isDecNominal S}.

HB.factory Record isSubDecNominal
   (T : decNominalType) (P : pred T)
   S of isSub T P S := {
   pred_eqvar : Equivariant P;
}.

HB.builders Context T P S of isSubDecNominal T P S.

Open Scope fset_scope.
Open Scope fperm_scope.

Implicit Types (x : T) (a : S) (s : {fperm name}) (N : {fset name}).

HB.instance Definition _ :=
  isSubNominal.Build T P S pred_eqvar.

Definition sub_names a := names (\val a).

Lemma sub_namesP a : minsupp a (sub_names a).
Proof.
have := namesP (\val a); rewrite app_minsupp_eqv //; exact: val_inj.
Qed.

HB.instance Definition _ :=
  Nominal_isDecNominal.Build S sub_namesP.

HB.end.
