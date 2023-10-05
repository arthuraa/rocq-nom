From Coq Require Import Ascii String.
From HB Require Import structures.
From mathcomp Require Import all_ssreflect.
From extructures Require Import ord.
From nominal Require Import structures.

#[hnf] HB.instance Definition _ := isTrivialNominal.Build void.
#[hnf] HB.instance Definition _ := isTrivialNominal.Build unit.
#[hnf] HB.instance Definition _ := isTrivialNominal.Build bool.
#[hnf] HB.instance Definition _ := isTrivialNominal.Build nat.
#[hnf] HB.instance Definition _ := isTrivialNominal.Build comparison.
#[hnf] HB.instance Definition _ := isTrivialNominal.Build ascii.
#[hnf] HB.instance Definition _ := isTrivialNominal.Build string.
#[hnf] HB.instance Definition _ := isTrivialNominal.Build Prop.
