From Coq Require Import Logic.FunctionalExtensionality.
From Coq Require Import Logic.PropExtensionality.
From Coq Require Import Logic.Description.

From mathcomp Require Import ssreflect ssrfun ssrbool.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Lemma PropE P Q : (P <-> Q) -> P = Q.
Proof. exact: propositional_extensionality. Qed.

Lemma PropI (P : Prop) (p q : P) : p = q.
Proof. exact: proof_irrelevance. Qed.

Lemma funE (A : Type) (B : A -> Type) (f g : forall x, B x) :
  (forall x, f x = g x) -> f = g.
Proof. exact: functional_extensionality_dep. Qed.

Lemma uchoose (A : Type) (P : A -> Prop) : (exists! x, P x) -> {x : A | P x}.
Proof. exact: constructive_definite_description. Qed.

Lemma memE (T : Type) (p q : mem_pred T) :
  (forall x, in_mem x p = in_mem x q) ->
  p = q.
Proof.
case: p q => [p] [q] e; congr Mem; apply/funE => x.
exact: (e x).
Qed.
