From Stdlib Require Import Ascii String.

From HB Require Import structures.

From mathcomp Require Import
  ssreflect ssrfun ssrbool ssrnat eqtype seq choice fintype tuple bigop
  generic_quotient.

From deriving Require Import deriving.

From extructures Require Import ord fset fmap ffun fperm.

From nominal Require Import axioms name structures.
From nominal.instances Require Import trivial function.
From nominal.support Require Import basic.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section MemPredRenaming.

Variable T : renamingType.

Implicit Types (p : mem_pred T) (x y : T) (s : {fperm name}).

HB.instance Definition _ :=
  hasRenaming.Build (mem_pred T)
    (fun s p => Mem (rename s (in_mem^~ p))).

Lemma rename_memE s x p : in_mem (rename s x) (rename s p) = in_mem x p.
Proof. by rewrite /in_mem /= rename_funE. Qed.

Lemma rename_mem_pred1 : ren_left_id (mem_pred T).
Proof. by case=> p; congr (Mem _); rewrite rename1. Qed.

Lemma rename_mem_predA : ren_associative (mem_pred T).
Proof. by move=> s1 s2 p; congr (Mem _); rewrite -renameA. Qed.

HB.instance Definition _ :=
  isRenaming.Build (mem_pred T) rename_mem_pred1 rename_mem_predA.

Global Instance in_mem_eqvar : Equivariant (@in_mem T).
Proof.
apply/eqvarIf2 => /= s x [p] /=; rewrite /in_mem /= /in_mem /=.
by rewrite rename_funE.
Qed.

Lemma memER s (p q : mem_pred T) :
  (forall x, in_mem x p = in_mem (rename s x) q) ->
  rename s p = q.
Proof.
move=> e; apply/memE=> x.
by rewrite -[x in LHS](renameKV s) rename_memE e renameKV.
Qed.

End MemPredRenaming.
