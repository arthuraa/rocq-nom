From HB Require Import structures.
From mathcomp Require Import all_boot.
From extructures Require Import ord fset fmap ffun fperm.
From nominal Require Import name structures.
From nominal.support Require Import basic infer.

Section NameNominal.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Implicit Types (s : {fperm name}) (n : name).

HB.instance Definition _ := hasRenaming.Build name (fun s n => s n).

Lemma name_renameA : ren_associative name.
Proof. by move=> ???; symmetry; exact: fpermM. Qed.

Lemma renamenE s n : rename s n = s n. Proof. by []. Qed.

Definition name_names n := fset1 n.

Lemma name_namesP n : minsupp n (name_names n).
Proof.
apply: supp_lb2_minsupp.
- by move=> s; rewrite fdisjoints1 mem_finsuppN => /eqP.
- move=> n1 n2 /fset1P <-{n}; rewrite in_fset1 eq_sym => <-.
  exact/eqP/fperm2L.
Qed.

#[hnf]
HB.instance Definition _ :=
  isDecNominal.Build name name_renameA name_namesP.

Lemma namesnE n : names n = fset1 n.
Proof. by []. Qed.

Lemma namesnP n' n : reflect (n' = n) (n' \in names n).
Proof. rewrite in_fset1; exact/eqP. Qed.

End NameNominal.
