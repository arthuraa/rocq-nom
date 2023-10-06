From Coq Require Import Ascii String.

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

Section OptionRenamingType.

Variable T : renamingType.
Implicit Type x : option T.

HB.instance Definition _ :=
  hasRenaming.Build (option T) (fun s => omap (rename s)).

Lemma renameoE s x : rename s x = omap (rename s) x.
Proof. by []. Qed.

Lemma option_rename1 : ren_left_id (option T).
Proof. by case=> //= a; rewrite renameoE /= rename1. Qed.

Lemma option_renameA : ren_associative (option T).
Proof. by move=> ?? [] //= a; rewrite renameoE /= renameA. Qed.

#[hnf]
HB.instance Definition _ :=
  isRenaming.Build (option T) option_rename1 option_renameA.

Global Instance Some_eqvar : Equivariant (@Some T).
Proof. exact/eqvarIf. Qed.

Global Instance None_eqvar : Equivariant (@None T).
Proof. by []. Qed.

Global Instance isSome_eqvar : Equivariant (@isSome T).
Proof. by apply/eqvarIf => s [?|]. Qed.

End OptionRenamingType.

Global Instance obind_eqvar (T S : renamingType) : Equivariant (@obind T S).
Proof. by apply/eqvarIf2 => s f [x|] //=; rewrite rename_funE. Qed.

Global Instance oapp_eqvar (T S : renamingType) : Equivariant (@oapp T S).
Proof. by apply/eqvarIf3 => s f x [a|] //=; rewrite rename_funE. Qed.

Global Instance omap_eqvar (T S : renamingType) : Equivariant (@omap T S).
Proof. by apply/eqvarIf2 => s f [a|] //=; rewrite rename_funE. Qed.

#[hnf]
HB.instance Definition _ (T : renamingOrdType) :=
  Renaming.on (option T).

Section OptionNominalType.

Variable T : nominalType.
Implicit Types (x : option T) (a : T).

Lemma option_rename_nominalP x : exists N, finsupp x N.
Proof.
case: x=> [a|]; last by exists fset0.
apply: app_has_finsupp_eqv; exact: nominalP.
Qed.

#[hnf]
HB.instance Definition _ :=
  Renaming_isNominal.Build (option T) option_rename_nominalP.

End OptionNominalType.

#[hnf]
HB.instance Definition _ (T : nominalOrdType) :=
  Nominal.on (option T).

Section OptionDecNominalType.

Variable T : decNominalType.
Implicit Type x : option T.

Definition option_names x :=
  match x with
  | Some x => names x
  | None => fset0
  end.

Lemma option_renameP x : minsupp x (option_names x).
Proof.
case: x => [a|]; last exact: minsupp0.
rewrite app_minsupp_eqv; [exact: namesP|exact: Some_inj].
Qed.

HB.instance Definition _ :=
  Nominal_isDecNominal.Build (option T) option_renameP.

End OptionDecNominalType.

#[hnf]
HB.instance Definition _ (T : decNominalOrdType) :=
  DecNominal.on (option T).

Section OptionTrivialNominalType.

Variable T : trivialNominalType.

Lemma option_renameT : forall s (x : option T), rename s x = x.
Proof. by move=> s [x|]; rewrite renameoE //= renameT. Qed.

HB.instance Definition _ :=
  DecNominal_isTrivial.Build (option T) option_renameT.

End OptionTrivialNominalType.

#[hnf]
HB.instance Definition _ (T : trivialNominalOrdType) :=
  TrivialNominal.on (option T).
