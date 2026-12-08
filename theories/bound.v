From HB Require Import structures.

From mathcomp Require Import
  ssreflect ssrfun ssrbool ssrnat eqtype seq choice fintype tuple bigop
  generic_quotient.

From deriving Require Import deriving.

From extructures Require Import ord fset fmap ffun fperm.

From nominal Require Import axioms name structures.
From nominal.instances Require Import trivial name function fsfun mem fset.
From nominal.support Require Import basic function infer.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Module BoundEq.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Section Def.

Variable T : decNominalOrdType.
Variable l : T -> {fset name}.
Hypothesis eq_l : Equivariant l.

Implicit Types (x y : T) (s : {fperm name}).

Definition eq x y :=
  has (fun s => [&& finsupp s `#` names x `\` l x & rename s x == y])
      (fperm_on (names x `|` names y)).

Lemma eqP x y :
  reflect (exists2 s : {fperm name}, finsupp s `#` names x `\` l x &
                      rename s x = y)
          (eq x y).
Proof.
apply/(iffP idP); first by case/hasP=> s s_in /andP [dis /eqP e]; eauto.
case=> s dis e; rewrite /eq /=; apply/hasP.
have inj: {in names x &, injective s} by move=> ????; apply: fperm_inj.
exists (fperm s (names x)).
  by rewrite -in_fperm_on -e -[names (rename _ _)]rename_funEV finsupp_fperm.
apply/andP; split.
  move: dis; rewrite 2![_ `#` _ `\` _]fdisjoint_sym.
  move=> /fdisjointP dis; apply/fdisjointP=> n n_in.
  move: (dis _ n_in); rewrite 2!mem_finsuppN=> /eqP {2}<-; apply/eqP.
  by apply/fpermE=> //; case/fsetDP: n_in.
rewrite -e; apply/eqP.
apply: (eq_in_rename (@supp_names _ x))=> n n_in; exact/fpermE.
Qed.

Lemma eq_refl : reflexive eq.
Proof.
move=> x; apply/eqP; exists 1; first by rewrite finsupp1 /fdisjoint fset0I.
by rewrite rename1.
Qed.

Lemma eq_sym : symmetric eq.
Proof.
apply/symmetric_from_pre=> x y /eqP [s dis re].
apply/eqP; exists s^-1; last by rewrite -re renameK.
rewrite finsupp_inv -{}re -rename_funEV -[l _]rename_funEV -rename_funEV2.
by rewrite renameJ // namesfsnE.
Qed.

Lemma eq_trans : transitive eq.
Proof.
move=> z x y /eqP [s1 dis1 re1] /eqP [s2 dis2 re2].
apply/eqP.
exists (s2 * s1); last by rewrite -renameA re1.
move: {re2} dis2; rewrite -{}re1 -rename_funEV -[l _]rename_funEV.
rewrite -rename_funEV2 renameJ ?namesfsnE // => dis2.
by apply: (fdisjointSl (finsupp_mul _ _)); rewrite fdisjointUl dis2.
Qed.

Definition equivRel := Eval hnf in EquivRel eq eq_refl eq_sym eq_trans.

End Def.

End BoundEq.

Canonical BoundEq.equivRel.

Section Bound.

Local Open Scope quotient_scope.
Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Variable T : decNominalOrdType.
Variable l : T -> {fset name}.
Hypothesis eq_l : Equivariant l.

CoInductive bound := Bound of {eq_quot BoundEq.equivRel eq_l}.

Definition quot_of_bound b := let: Bound b := b in b.

#[hnf] HB.instance Definition _ := [isNew for quot_of_bound].
#[hnf] HB.instance Definition _ := [Equality of bound by <:].
#[hnf] HB.instance Definition _ := [Choice of bound by <:].
#[hnf] HB.instance Definition _ := [Ord of bound by <:].

End Bound.

Arguments bound {T} l {eq_l}.

HB.lock Definition bind {T : decNominalOrdType} {l : T -> {fset name}}
    {eq_l : Equivariant l} (x : T) : bound l :=
  Bound (\pi_{eq_quot BoundEq.equivRel eq_l} x)%qT.

HB.lock Definition unbind (T : decNominalOrdType) (l : T -> {fset name})
    (eq_l : Equivariant l) (D : {fset name}) (bx : bound l) : T :=
  let x := repr (val bx) in
  rename (avoid (D `\` (names x `\` l x))%fset (names x)) x.

Section Bound.

Local Open Scope quotient_scope.
Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Variable T : decNominalOrdType.
Variable l : T -> {fset name}.
Hypothesis eq_l : Equivariant l.

Local Abbreviation bound := (@bound T l eq_l).
Local Abbreviation bind := (@bind T l eq_l).
Local Abbreviation unbind := (@unbind T l eq_l).

Implicit Types (D : {fset name}) (x : T).
Implicit Types (bx : bound).

Lemma unbindK D : cancel (unbind D) bind.
Proof.
case=> bx; rewrite bind.unlock unbind.unlock /=; congr Bound.
symmetry; rewrite -[LHS]reprK /=; apply/eqmodP/BoundEq.eqP.
eexists; last by eauto.
move: (repr bx)=> {bx} x.
move: (supp_avoid (D `\` (names x `\` l x)) (names x)).
apply: fdisjointSr; apply/fsubsetP=> n /fsetDP [n_in n_nin].
by rewrite !(in_fsetD, negb_and, negb_or, negbK) /= n_in n_nin.
Qed.

Lemma unbindP D bx : D `#` l (unbind D bx).
Proof.
case: bx=> bx; rewrite unbind.unlock /=.
move: (repr bx) => {bx} x.
set s := avoid (D `\` (names x `\` l x)) (names x); set x' := rename _ _.
rewrite -(fsetID D (names x `\` l x)) fdisjointUl; apply/andP; split.
  apply: (fdisjointSl (fsubsetIr _ _)).
  suff ->: names x `\` l x = names x' `\` l x'.
    rewrite fdisjoint_sym; apply/fdisjointP=> n n_in.
    by rewrite in_fsetD negb_and negbK n_in.
  symmetry.
  rewrite /x' -rename_funEV -[l _]rename_funEV -rename_funEV2.
  rewrite renameJ // namesfsnE.
  move: (supp_avoid (D `\` (names x `\` l x)) (names x)).
  apply: fdisjointSr; apply/fsubsetP=> n /fsetDP [n_in n_nin].
  by rewrite !(in_fsetD, negb_and, negb_or, negbK) /= n_in n_nin.
rewrite fdisjoint_sym /x' -[l x']namesfsnE; apply: (@fdisjointSl _ _ (names x')).
- exact/names_fsubsetP/app_supp_eqv/supp_names.
- rewrite /x' -rename_funEV /s; exact: avoidP.
Qed.

Lemma bind_eqP x1 x2 :
  (exists2 s : {fperm name},
      finsupp s `#` names x1 `\` l x1 &
        rename s x1 = x2) <->
    bind x1 = bind x2.
Proof.
rewrite bind.unlock /=; split.
  by move=> /BoundEq.eqP e; congr Bound; apply/eqmodP.
by move=> [] /eqmodP/BoundEq.eqP.
Qed.

(* FIXME: Find better name for this *)
Lemma bind_eqPs x1 x2 :
  (exists s : {fperm name},
      [/\ finsupp s `#` names x1 `\` l x1,
          finsupp s `<=` l x1 `|` l x2 &
          rename s x1 = x2]) <->
    bind x1 = bind x2.
Proof.
rewrite bind.unlock /=; split.
  move=> [s [dis sub e]]; congr Bound; apply/eqmodP.
  by apply/BoundEq.eqP; eauto.
move=> [] /eqmodP/BoundEq.eqP [s dis <- {x2}].
(* FIXME: This might be useful somewhere else *)
have sub : finsupp (fperm s (names x1)) `<=` finsupp s.
  apply/fsubsetP=> /= n n_in.
  case/fsubsetP/(_ _ n_in)/fsetUP: (finsupp_fperm s (names x1))=> [n_in_x1|].
    by move: n_in; rewrite !mem_finsupp fpermE // => ????; apply: fperm_inj.
  case/imfsetP => n' n'_in e_n'; move: n_in; rewrite e_n'.
  rewrite fperm_finsupp.
  have -> : s n' = fperm s (names x1) n'.
    by rewrite fpermE // => ????; apply: fperm_inj.
  rewrite fperm_finsupp mem_finsupp fpermE ?mem_finsupp // => ????.
  exact: fperm_inj.
exists (fperm s (names x1)).
split; last by rewrite -renameP //; exact: supp_names.
  by apply: fdisjointSl; eauto.
apply/fsubsetP=> n n_in.
case/fsubsetP/(_ _ n_in)/fsetUP: (finsupp_fperm s (names x1)) => n_in_x.
  move/fsubsetP/(_ _ n_in) in sub; move/fdisjointP/(_ _ sub): dis.
  by rewrite in_fsetD negb_and negbK n_in_x orbF in_fsetU => ->.
case/imfsetP: n_in_x n_in => {} n n_in -> sn_in.
move/fsubsetP/(_ _ sn_in): sub; rewrite fperm_finsupp => n_in_s.
apply/fsetUP; right; rewrite -[l _]rename_funEV -renamenE.
rewrite -[mem _]rename_funEV -rename_funEV2 renameT.
move/fdisjointP/(_ _ n_in_s): dis.
by rewrite in_fsetD negb_and negbK n_in orbF.
Qed.

CoInductive ubind_spec D x : T -> Prop :=
| UBindSpec (s : {fperm name}) of finsupp s `#` names x `\` l x
  & finsupp s `#` D : ubind_spec D x (rename s x).

Lemma ubindP D x : D `#` l x -> ubind_spec D x (unbind D (bind x)).
Proof.
case/esym/bind_eqP: (unbindK D (bind x)) (unbindP D (bind x))=> s dis <- disx.
pose s' := fperm s (l x).
have dis': finsupp s' `#` names x `\` l x.
  apply: (fdisjointSl (finsupp_fperm s (l x))).
  rewrite fdisjoint_sym; apply/fdisjointP=> n /fsetDP [] n_in n_nin.
  rewrite in_fsetU negb_or n_nin /=.
  have e : s n = n.
    apply/finsuppPn; move: dis; rewrite fdisjoint_sym; move/fdisjointP; apply.
    by apply/fsetDP; split.
  rewrite -e mem_imfset_inj //; exact: fperm_inj.
have e: rename s x = rename s' x.
  apply/(eq_in_rename (@supp_names _ x))=> n n_in; symmetry; rewrite /s'.
  have [n_in'|n_nin] := boolP (n \in l x).
    rewrite fpermE // => ????; exact: fperm_inj.
  by transitivity n; last symmetry; apply/finsuppPn; [move: dis'|move: dis];
  rewrite fdisjoint_sym; move/fdisjointP; apply; apply/fsetDP; split.
move=> dis''; rewrite e; apply: UBindSpec=> //; rewrite fdisjoint_sym.
apply: (fdisjointSr (finsupp_fperm _ _)).
by rewrite fdisjointUr dis'' /= -renamefsE rename_funEV.
Qed.

Lemma ubindP0 x : ubind_spec fset0 x (unbind fset0 (bind x)).
Proof. exact: ubindP (fdisjoint0s _). Qed.

HB.instance Definition _ :=
  hasRenaming.Build bound (fun s bx => bind (rename s (unbind fset0 bx))).

Let bound_rename_morph s x : rename s (bind x) = bind (rename s x).
Proof.
rewrite [in LHS]/rename /=; case: ubindP0=> s' dis _; apply/esym/bind_eqP.
exists (s * s' * s^-1); last by rewrite -renameA (renameK s) renameA.
rewrite finsuppJ -renamefsE -[l _]rename_funEV -[names _]rename_funEV.
by rewrite -!rename_funEV2.
Qed.

Definition bound_names bx :=
  let x := unbind fset0 bx in
  names x `\` l x.

Let bound_names_morph x : bound_names (bind x) = names x `\` l x.
Proof.
rewrite /bound_names; case: ubindP0=> s' dis _.
rewrite -[l _]rename_funEV -[names _]rename_funEV -rename_funEV2.
by rewrite renameJ // namesfsnE.
Qed.

Lemma bound_renameA : ren_associative bound.
Proof.
move=> s1 s2 bx; rewrite -[bx](unbindK fset0).
rewrite bound_rename_morph //= bound_rename_morph //= ?renameA.
by rewrite bound_rename_morph.
Qed.

Lemma bound_namesP bx : minsupp bx (bound_names bx).
Proof.
apply: supp_lb2_minsupp.
- move=> s.
  rewrite -[bx](unbindK fset0) bound_names_morph; move: (unbind _ _)=> {bx} x.
  rewrite bound_rename_morph => dis; apply/esym/bind_eqP; eexists=> //.
  exact: dis.
- move=> /= n n'.
  rewrite -[bx](unbindK fset0) bound_names_morph; set s := fperm2 n n'.
  move/(mem_imfset (rename s)); rewrite -[rename s @` _]renamefsE.
  move: {bx} (unbind _ _)=> x; rewrite bound_rename_morph {1}/s renamenE.
  rewrite fperm2L => n'_in e; rewrite -bound_names_morph -e bound_names_morph.
  by rewrite -rename_funEV -[l _]rename_funEV -rename_funEV2.
Qed.

HB.instance Definition _ :=
  isDecNominal.Build bound bound_renameA bound_namesP.

Global Instance bind_eqvar : Equivariant bind.
Proof. apply/eqvarIf => x; exact: bound_rename_morph. Qed.

Lemma namesbE x : names (bind x) = names x `\` l x.
Proof. exact: bound_names_morph. Qed.

Section Elim.

Variable S : decNominalType.
Variable f : T -[fs]-> S.
Hypothesis f_binds :
  forall N x, supp f N -> N `#` l x -> names (f x) `#` l x.
Implicit Types y : S.

Lemma elimb_def bx :
  {y | forall x N, supp f N -> N `#` l x -> bx = bind x -> y = f x}.
Proof.
apply: uchoose; have [N1 fsN1] := nominalP f.
move: (unbind _ _) (unbindK N1 bx) (unbindP N1 bx) => x1 e1 x1P.
exists (f x1); split; last by move=> y yP; have <- // := yP x1 N1 fsN1.
move=> x2 N2 fsN2 x2P; rewrite -{}e1 => e.
have {}x1P: N1 `&` N2 `#` l x1 by apply: fdisjointSl x1P; exact: fsubsetIl.
have {}x2P: N1 `&` N2 `#` l x2 by apply: fdisjointSl x2P; exact: fsubsetIr.
have fsN := suppI fsN1 fsN2.
move: (_ `&` _) => {N1 N2 fsN1 fsN2} /= N in x1P x2P fsN *.
case/bind_eqPs: e => {bx} [s [s_x1 s_sub x1x2]].
have xP : N `#` l x1 `|` l x2 by rewrite fdisjointUr x1P.
have s_N: finsupp s `#` N by rewrite fdisjoint_sym; exact: fdisjointSr xP.
rewrite -x1x2 -[in RHS](fsN _ s_N) rename_fsfunE.
suff e : supp (f x1) (N `|` names x1 `\` l x1).
  by rewrite e // fdisjointUr s_N.
have fs_f: supp (fsfun_val f) (N `|` names x1).
  rewrite supp_eqv_inj; first exact: fsfun_val_inj.
  by apply: suppS fsN; rewrite fsubsetUl.
have fs_x1: supp x1 (N `|` names x1).
  by apply: suppS (@supp_names _ x1); rewrite fsubsetUr.
have names_ub: names (f x1) `<=` N `|` names x1.
  exact/names_fsubsetP/app_supp.
apply/names_fsubsetP; have -> : N = N `\` l x1 by exact/esym/fsetDidPl.
have <- : names (f x1) `\` l x1 = names (f x1).
  by apply/fsetDidPl/f_binds; eauto.
by rewrite -fsetDUl fsetSD.
Qed.

Definition elimb bx := sval (elimb_def bx).

Lemma elimbE x N :
  supp f N ->
  N `#` l x ->
  elimb (bind x) = f x.
Proof.
rewrite /elimb; case: elimb_def => /= y yP fs_f N_x.
exact: yP fs_f N_x _.
Qed.

End Elim.

End Bound.

Arguments ubindP {_ _ _ _ _} _.

Section TrivialNominalType.

Variable T : trivialNominalOrdType.
Variable l : T -> {fset name}.
Hypothesis eq_l : Equivariant l.

Let bound_renameT s (bx : bound l) : rename s bx = bx.
Proof.
rewrite -(unbindK fset0 bx) -rename_funE [rename s bind]rename0.
by rewrite renameT.
Qed.

HB.instance Definition _ :=
  DecNominal_isTrivial.Build (bound l) bound_renameT.

End TrivialNominalType.
