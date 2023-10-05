From Coq Require Import Ascii String.

From HB Require Import structures.

From mathcomp Require Import
  ssreflect ssrfun ssrbool ssrnat eqtype seq choice fintype tuple bigop
  generic_quotient.

From deriving Require Import deriving.

From extructures Require Import ord fset fmap ffun fperm.

From nominal Require Import axioms name structures.
From nominal.instances Require Import trivial function.
From nominal.support Require Import basic function solver.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

#[global]
Instance eq_op_eqvar (T : renamingOrdType) : Equivariant (@eq_op T).
Proof.
apply/eqvarIf2 => /= s x y; rewrite inj_eq //; exact: @rename_inj.
Qed.

Global Instance iter_eqvar (T : renamingType) : Equivariant (@iter T).
Proof.
apply/eqvarIf3=> /= s k f x; elim: k=> [|k IH] //=; solve_rename_eq.
Qed.

HB.factory Record CanIsNominal S of Renaming S := {
  T : nominalType;
  f : T -> S;
  g : S -> T;
  eqv_f : Equivariant f;
  gK : cancel g f;
}.

HB.builders Context S & CanIsNominal S.

Lemma cancel_nominalP (x : S) : exists N, finsupp x N.
Proof.
have [N NP] := nominalP (g x); exists N; rewrite -[x]gK.
apply: app_finsupp_eqv => //; exact: eqv_f.
Qed.

HB.instance Definition _ :=
  Renaming_isNominal.Build S cancel_nominalP.

HB.end.
