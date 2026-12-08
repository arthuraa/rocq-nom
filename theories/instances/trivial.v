From Stdlib Require Import Ascii String.
From HB Require Import structures.
From mathcomp Require Import boot.
From extructures Require Import ord.
From nominal Require Import structures.

#[hnf] HB.instance Definition _ := isTrivialNominal.Build void.
#[hnf] HB.instance Definition _ := isTrivialNominal.Build unit.
#[hnf] HB.instance Definition _ := isTrivialNominal.Build bool.
#[hnf] HB.instance Definition _ := isTrivialNominal.Build nat.
#[hnf] HB.instance Definition _ := isTrivialNominal.Build comparison.
(* No [#[hnf]] for [ascii] and [string]: their orders are derived, and
   normalizing the derived instances makes comparing the renaming structures
   of, e.g., [{fmap string -> T}] obtained through different paths very
   slow. *)
HB.instance Definition _ := isTrivialNominal.Build ascii.
HB.instance Definition _ := isTrivialNominal.Build string.
#[hnf] HB.instance Definition _ := isTrivialNominal.Build Prop.
