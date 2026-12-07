From HB Require Import structures.

From mathcomp Require Import
  ssreflect ssrfun ssrbool ssrnat eqtype seq choice fintype tuple bigop
  generic_quotient.

From deriving Require Import deriving.

From extructures Require Import ord fset fmap ffun fperm.

From nominal Require Import axioms name structures.
From nominal.instances Require Import trivial function.
From nominal.support Require Import basic function infer.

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

Lemma sub_rename_proof s a : P (rename s (\val a)).
Proof.
rewrite -{1}[P](rename0 s); last exact: pred_eqvar.
by rewrite (rename_funE s P) valP.
Qed.

HB.instance Definition _ :=
  hasRenaming.Build S
    (fun s a => Sub (rename s (\val a)) (sub_rename_proof s a)).

Lemma sub_rename1 : ren_left_id S.
Proof. by move=> a; apply: val_inj; rewrite SubK rename1. Qed.

Lemma sub_renameA : ren_associative S.
Proof.
move=> s1 s2 a; apply: val_inj.
by rewrite !SubK -renameA; congr (rename _ _).
Qed.

HB.instance Definition _ :=
  isRenaming.Build S sub_rename1 sub_renameA.

Lemma val_eqvar : Equivariant (fun a => \val a).
Proof. by apply/eqvarIf=> /= s x; rewrite SubK. Qed.

HB.instance Definition _ :=
  Renaming_isSubRenaming.Build T P S val_eqvar.

HB.end.

Global Existing Instance val_eqvar.

#[export]
Instance val_eqvar_inj (T : renamingType) (P : pred T)
  (S : subRenamingType P) : EqvarInj (fun x : S => val x).
Proof. split; [exact: val_inj|exact: val_eqvar]. Qed.

Section SubRenamingTheory.

Variables (T : renamingType) (P : pred T) (S : subRenamingType P).

Implicit Types (a : S) (N : {fset name}).

Lemma supp_val a N : supp (\val a) N = supp a N.
Proof. rewrite supp_eqv_inj //; exact: val_inj. Qed.

Lemma minsupp_val a N : minsupp (\val a) N = minsupp a N.
Proof. rewrite app_minsupp_eqv //; exact: val_inj. Qed.

End SubRenamingTheory.

#[short(type="subNominalType")]
HB.structure Definition SubNominal (T : renamingType) (P : pred T) :=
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

Lemma nominalP a : exists N, supp a N.
Proof.
have [N NP] := nominalP (\val a); exists N.
by rewrite supp_val in NP.
Qed.

HB.instance Definition _ :=
  Renaming_isNominal.Build S nominalP.

HB.end.

#[short(type="subDecNominalType")]
HB.structure Definition SubDecNominal (T : renamingType) (P : pred T) :=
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
Proof. by have := namesP (\val a); rewrite minsupp_val. Qed.

HB.instance Definition _ :=
  Nominal_isDecNominal.Build S sub_namesP.

HB.end.

Section SubDecNominalTheory.

Variables (T : decNominalType) (P : pred T) (S : subDecNominalType P).

Implicit Types (a : S) (N : {fset name}).

Lemma names_val a : names (\val a) = names a.
Proof. by apply/eq_names; rewrite minsupp_val; exact: namesP. Qed.

End SubDecNominalTheory.

HB.structure Definition SubTrivialNominal (T : renamingType) (P : pred T) :=
  {S of SubDecNominal T P S & DecNominal_isTrivial S}.

HB.factory Record isSubTrivialNominal
  (T : trivialNominalType) (P : pred T) S of SubDecNominal T P S := {}.

HB.builders Context (T : trivialNominalType) (P : pred T) S
  & isSubTrivialNominal T P S.

Implicit Types (s : {fperm name}) (a : S).

Lemma renameT s a : rename s a = a.
Proof. by apply/names0P; rewrite -names_val namesT. Qed.

HB.instance Definition _ :=
  DecNominal_isTrivial.Build S renameT.

HB.end.
