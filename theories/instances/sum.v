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

Section SumRenamingType.

Variable T S : renamingType.

Implicit Types (x y : T + S) (a : T) (b : S).

HB.instance Definition _ :=
  hasRenaming.Build (T + S)%type (fun s x =>
    match x with
    | inl x => inl (rename s x)
    | inr x => inr (rename s x)
    end).

Lemma sum_rename1 : ren_left_id (T + S).
Proof. case=> ? //=; [congr inl|congr inr]; exact/rename1. Qed.

Lemma sum_renameA : ren_associative (T + S).
Proof. by move=> ?? [] x //=; [congr inl|congr inr]; rewrite renameA. Qed.

#[hnf]
HB.instance Definition _ :=
  isRenaming.Build (T + S)%type sum_rename1 sum_renameA.

Global Instance inl_eqvar : Equivariant (@inl T S).
Proof. solve_equivariant. Qed.

Global Instance inr_eqvar : Equivariant (@inr T S).
Proof. solve_equivariant. Qed.

End SumRenamingType.

#[hnf]
HB.instance Definition _ (T S : renamingOrdType) :=
  Renaming.on (T + S)%type.

Section SumNominalType.

Variable T S : nominalType.

Lemma sum_rename_nominalP (x : T + S) : exists N, supp x N.
Proof.
by case: x => x; apply: app_has_supp_eqv; apply: nominalP.
Qed.

#[hnf]
HB.instance Definition _ :=
  Renaming_isNominal.Build (T + S)%type sum_rename_nominalP.

End SumNominalType.

#[hnf]
HB.instance Definition _ (T S : nominalOrdType) :=
  Nominal.on (T + S)%type.

Section SumDecNominalType.

Variable T S : decNominalType.

Implicit Types x : T + S.

Definition sum_names x :=
  match x with
  | inl x => names x
  | inr x => names x
  end.

Lemma sum_namesP x : minsupp x (sum_names x).
Proof.
case: x => x; rewrite app_minsupp_eqv; do ?[exact: namesP];
by move=> ?? [].
Qed.

#[hnf]
HB.instance Definition _ :=
  Nominal_isDecNominal.Build (T + S)%type sum_namesP.

End SumDecNominalType.

#[hnf]
HB.instance Definition _ (T S : decNominalOrdType) :=
  DecNominal.on (T + S)%type.
