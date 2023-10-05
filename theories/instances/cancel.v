From Coq Require Import Ascii String.

From HB Require Import structures.

From mathcomp Require Import ssreflect ssrfun.

From deriving Require Import deriving.

From nominal Require Import axioms name structures.
From nominal.instances Require Import function.
From nominal.support Require Import basic function.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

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
exact: (app_finsupp_eqv eqv_f).
Qed.

HB.instance Definition _ :=
  Renaming_isNominal.Build S cancel_nominalP.

HB.end.
