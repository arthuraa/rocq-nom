From HB Require Import structures.
From mathcomp Require Import all_ssreflect.
From extructures Require Import ord fset fmap ffun fperm.
From nominal Require Import axioms name structures.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section PreRenamingTheory.

Variable T : preRenamingType.

Implicit Types (s : {fperm name}) (x y z : T) (N : {fset name}).

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Definition finsupp_lb2 x N :=
  forall n n', n \in N -> rename (fperm2 n n') x = x -> n' \in N.

Lemma finsupp_lb2_minsupp x N :
  finsupp x N ->
  finsupp_lb2 x N ->
  minsupp x N.
Proof.
move=> x_N Nmin; split => // N' x_N'; apply/fsubsetP=> n n_N.
move: (fresh _) (freshP (N :|: N')) => n'.
rewrite in_fsetU negb_or; case/andP => n'_N n'_N'.
have [//|n_N'] := boolP (n \in N').
rewrite (Nmin _ _ n_N) // x_N' // in n'_N *.
apply: (fdisjoint_trans (fsubset_supp_fperm2 n n')).
by rewrite !fdisjointUl fdisjoint0s !fdisjoint1s n_N' n'_N'.
Qed.

Lemma finsuppS x N1 N2 : N1 :<=: N2 -> finsupp x N1 -> finsupp x N2.
Proof.
move=> N1_sub_N2 x_N1 s s_N1; apply: x_N1.
rewrite !(fdisjointC (supp s)) in s_N1 *; exact: fdisjoint_trans s_N1.
Qed.

End PreRenamingTheory.

Section RenamingTheory.

Variable T : renamingType.
Implicit Types (x y z : T) (s : {fperm name}) (N : {fset name}).
Implicit Types (n : name).

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Definition finsupp2 x N :=
  forall n n',
    n \notin N -> n' \notin N -> rename (fperm2 n n') x = x.

Lemma finsupp2_finsupp x N : finsupp2 x N -> finsupp x N.
move=> fs s.
elim/fperm2_rect: s=> [_|n n' s Pn Pn' IH].
  by rewrite -(fperm2xx (fresh N)) fs // freshP.
have [->|neq dis] := altP (n =P n'); first by rewrite fperm2xx fperm_mul1s.
have n_nin: n \notin N.
  move/fdisjointP: dis; apply; rewrite mem_supp fpermM /= (suppPn Pn).
  by rewrite fperm2L eq_sym.
have n'_nin := (fdisjointP dis _ Pn').
have {dis} /IH dis: fdisjoint (supp s) N.
  apply/fdisjointP=> n'' Pn''; move/fdisjointP: dis; apply.
  rewrite mem_supp fpermM /=; case: fperm2P; last by rewrite -mem_supp.
    by rewrite -fperm_supp in Pn''; move=> e; rewrite e (negbTE Pn) in Pn''.
  by move=> _; apply: contra Pn=> /eqP ->.
by rewrite -renameA dis fs.
Qed.

Class Equivariant x :=
  equivariantP : finsupp x fset0.

Lemma eqvarI x :
  (forall s, rename s x = x) ->
  Equivariant x.
Proof. move=> e s _; exact: e. Qed.

Lemma rename0 s x : Equivariant x -> rename s x = x.
Proof. by apply; rewrite fdisjoints0. Qed.

Lemma eqvar_finsupp x N : Equivariant x -> finsupp x N.
Proof. exact/finsuppS/fsub0set. Qed.

End RenamingTheory.
