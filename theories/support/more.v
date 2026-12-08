From Stdlib Require Import Ascii String.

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

#[global]
Instance eq_op_eqvar (T : renamingOrdType) : Equivariant (@eq_op T).
Proof.
apply/eqvarIf2 => /= s x y; rewrite inj_eq //; exact: @rename_inj.
Qed.

#[global]
Instance eq_eqvar (T : renamingType) : Equivariant (@eq T).
Proof.
apply/eqvarIf2 => /= s x y; rewrite renameT; apply: PropE; split => [->|] //.
exact: rename_inj.
Qed.

Global Instance iter_eqvar (T : renamingType) : Equivariant (@iter T).
Proof.
apply/eqvarIf3=> /= s k f x; elim: k=> [|k IH] //=; solve_rename_eq.
Qed.
