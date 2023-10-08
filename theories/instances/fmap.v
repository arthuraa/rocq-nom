From Coq Require Import Ascii String.

From HB Require Import structures.

From mathcomp Require Import
  ssreflect ssrfun ssrbool ssrnat eqtype seq choice fintype tuple bigop
  generic_quotient.

From deriving Require Import deriving.

From extructures Require Import ord fset fmap ffun fperm.

From nominal Require Import axioms name structures.
From nominal.instances Require Import trivial name function mem prod option.
From nominal.instances Require Import seq cancel fset.
From nominal.support Require Import basic function more solver.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section FMapRenamingType.

Variables (T : renamingOrdType) (S : renamingType).

Implicit Type (m : {fmap T -> S}).

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

HB.instance Definition _ :=
  hasRenaming.Build {fmap T -> S} (fun s m =>
    mkfmapfp (fun x => rename s (m (rename s^-1 x)))
      (rename s (domm m))).

Lemma fmap_renameE s m x : rename s m x = rename s (m (rename s^-1 x)).
Proof.
rewrite mkfmapfpE (mem_imfset_can _ _ (renameK s) (renameKV s)) mem_domm.
by case: (m _).
Qed.

Lemma fmap_rename1 : ren_left_id {fmap T -> S}.
Proof.
by move=> m; apply/eq_fmap=> x; rewrite fmap_renameE fperm1V !rename1.
Qed.

Lemma fmap_renameA : ren_associative {fmap T -> S}.
Proof.
move=> s1 s2 m; apply/eq_fmap=> x.
by rewrite !fmap_renameE !renameA fperm_inv_mul.
Qed.

#[hnf]
HB.instance Definition _ :=
  isRenaming.Build {fmap T -> S}
    fmap_rename1 fmap_renameA.
#[hnf]
HB.instance Definition _ :=
  Renaming.copy (FMap.fmap_type T S) {fmap T -> S}.

Lemma renamemE s m k : rename s m k = rename s (m (rename s^-1 k)).
Proof. exact: fmap_renameE. Qed.

Lemma eq_fmapR s m1 m2 :
  (forall x, rename s (m1 x) = m2 (rename s x)) ->
  rename s m1 = m2.
Proof.
by move=> e; apply/eq_fmap=> x; rewrite renamemE e renameKV.
Qed.

Global Instance getm_eqvar : Equivariant (@getm T S).
Proof. by apply/eqvarIf2 => /= s m x; rewrite renamemE renameK. Qed.

Global Instance setm_eqvar : Equivariant (@setm T S).
Proof.
apply/eqvarIf3=> /= s m x1 y; apply/eq_fmapR=> /= x2.
rewrite !setmE; solve_rename_eq.
Qed.

Global Instance remm_eqvar : Equivariant (@remm T S).
Proof.
apply/eqvarIf2=> /= s x1 y; apply/eq_fmapR=> x2.
rewrite !remmE; solve_rename_eq.
Qed.

Global Instance filterm_eqvar : Equivariant (@filterm T S).
Proof.
apply/eqvarIf2=> /= s f m; apply/eq_fmapR=> x.
by rewrite !filtermE; solve_rename_eq.
Qed.

Global Instance unionm_eqvar : Equivariant (@unionm T S).
Proof.
apply/eqvarIf2=> /= s m1 m2; apply/eq_fmapR=> x.
by rewrite !unionmE; solve_rename_eq.
Qed.

Global Instance emptym_eqvar : Equivariant (@emptym T S).
Proof. by apply/eqvarI=> s; apply/eq_fmapR. Qed.

Global Instance mkfmap_eqvar : Equivariant (@mkfmap T S).
Proof.
apply/eqvarIf=> s kvs; elim: kvs=> /= [|[k v] kvs IH] /=; solve_rename_eq.
Qed.

Global Instance mkfmapf_eqvar : Equivariant (@mkfmapf T S).
Proof.
apply/eqvarIf2=> /= s f X; apply/eq_fmapR=> x.
rewrite !mkfmapfE; solve_rename_eq.
Qed.

Global Instance mkfmapfp_eqvar : Equivariant (@mkfmapfp T S).
Proof.
apply/eqvarIf2=> /= s f X; apply/eq_fmapR=> x.
rewrite !mkfmapfpE; solve_rename_eq.
Qed.

Global Instance domm_eqvar : Equivariant (@domm T S).
Proof.
apply/eqvarIf=> /= s m; apply/eq_fsetR=> x.
rewrite !mem_domm -[LHS](renameT s); solve_rename_eq.
Qed.

End FMapRenamingType.

#[hnf]
HB.instance Definition _ (T S : renamingOrdType) :=
  Renaming.on (FMap.fmap_type T S).
#[hnf]
HB.instance Definition _ (T S : renamingOrdType) :=
  Renaming.on {fmap T -> S}.

Global Instance codomm_eqvar (T S : renamingOrdType) :
  Equivariant (@codomm T S).
Proof.
apply/eqvarIf=> /= s m; apply/eq_fsetR=> y.
apply/(sameP idP)/(iffP idP).
- case/codommP=> x; rewrite renamemE => m_x.
  apply/codommP; exists (rename s^-1 x)%fperm.
  by case: (m _) m_x => // y' [/rename_inj ->].
- case/codommP=> x m_x; apply/codommP; exists (rename s x).
  by rewrite renamemE renameK m_x.
Qed.

Section FMapNominalType.

Variables (T : nominalOrdType) (S : nominalType).

Implicit Types (m : {fmap T -> S}).

#[hnf]
HB.instance Definition _ :=
  CanIsNominal.Build (FMap.fmap_type T S) _ (@fmvalK T S).
#[hnf]
HB.instance Definition _ :=
  Nominal.copy {fmap T -> S} (FMap.fmap_type T S).

End FMapNominalType.

#[hnf]
HB.instance Definition _ (T S : nominalOrdType) :=
  Nominal.on (FMap.fmap_type T S).
#[hnf]
HB.instance Definition _ (T S : nominalOrdType) :=
  Nominal.on {fmap T -> S}.

(* MOVE *)
Section DommSpec.

Variables (T : ordType) (S : Type).
Implicit Types (m : {fmap T -> S}) (x : T) (y : S).

Variant domm_spec m x : option S -> bool -> Type :=
| InDomm y of x \in domm m & m x = Some y : domm_spec m x (Some y) true
| NotinDomm of x \notin domm m & m x = None : domm_spec m x None false.

Lemma dommP' m x : domm_spec m x (m x) (x \in domm m).
Proof.
by rewrite mem_domm; case mx: (m x) => [y|] //=; constructor;
rewrite // mem_domm mx.
Qed.

Lemma eq_fmap' m1 m2 :
  domm m1 = domm m2 ->
  (forall x, x \in domm m1 -> x \in domm m2 -> m1 x = m2 x) ->
  m1 = m2.
Proof.
move=> edom evals; apply/eq_fmap => x.
case: (dommP' m2 x) => [y|] xdom2 m2x.
- by rewrite -m2x; apply: evals; rewrite // edom.
- by apply/dommPn; rewrite edom.
Qed.

End DommSpec.
(* /MOVE *)

Section FMapDecNominalOrdType.

Variables (T : decNominalOrdType) (S : decNominalType).

Implicit Types (m : {fmap T -> S}) (x : T) (y : S).

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Definition fmap_names m :=
  names (domm m) :|: names ((fun x => names (m x)) @: domm m).

(*
Lemma fmap_namesE m :
  fmap_names m = names ((fun x => names x :|: names (m x)) @: domm m).
Proof.
apply/eq_fset=> /= n; apply/(sameP idP)/(iffP idP).
- rewrite namesfsE /=; case/bigcupP=> /= _ /imfsetP [x ? ->] _.
  by rewrite namesfsnE => n_in; apply/bigcupP; exists x.
- rewrite namesfsE /=; case/bigcupP=> x xdom _ nx; apply/bigcupP.
  exists (names x :|: names (m x)); rewrite // ?namesfsnE //.
  by apply/imfsetP; exists x.
Qed.
*)

Local Instance fmap_names_eqvar : Equivariant fmap_names.
Proof. by rewrite /fmap_names; solve_equivariant'. Qed.

Lemma fmap_namesP m : minsupp m (fmap_names m).
Proof.
apply/minsupp_eqv=> s; rewrite fdisjointUr; case/andP=> sdom scodom.
have edom: domm (rename s m) = rename s (domm m).
  by rewrite -[rename s (domm m)]rename_funE [rename s domm]rename0.
apply/eq_fmap'; first by rewrite edom finsupp_names.
move=> x; rewrite edom; case/imfsetP => {}x mx -> _; rewrite renamemE renameK.
have s_x: supp s :#: names x.
  move: sdom; rewrite ![supp s :#: _]fdisjointC; apply: fdisjoint_trans.
  by apply/bigcup_sup => //; apply/dommP; exists y1.
rewrite [rename s x]finsupp_names //.
suff ?: supp s :#: names (m x) by rewrite finsupp_names.
suff ?: names (m x) :<=: names ((fun x => names (m x)) @: domm m).
  move: scodom; rewrite ![supp s :#: _]fdisjointC; exact: fdisjoint_trans.
apply/fsubsetP=> /= n n_mx; apply/bigcupP.
exists (names (m x)); rewrite // ?namesfsnE //.
by apply/imfsetP; exists x.
Qed.

#[hnf]
HB.instance Definition _ :=
  Nominal_isDecNominal.Build (FMap.fmap_type T S) fmap_namesP.
#[hnf]
HB.instance Definition _ :=
  DecNominal.copy {fmap T -> S} (FMap.fmap_type T S).

Lemma namesmP n m :
  reflect (exists2 x, x \in domm m & n \in names x :|: names (m x))
          (n \in names m).
Proof.
apply/(iffP idP).
- case/fsetUP; case/bigcupP => /=.
  + by move=> x mx _ nx; exists x; rewrite // in_fsetU nx.
  + move=> _ /imfsetP [x mx ->] _; rewrite namesfsnE => nmx.
    by exists x; rewrite // in_fsetU orbC nmx.
- case=> x mx /fsetUP [nx|nmx]; apply/fsetUP; [left|right].
  + by apply/bigcupP; exists x.
  + apply/bigcupP; exists (names (m x)); rewrite // ?namesfsnE //.
    by apply/imfsetP; exists x.
Qed.

Lemma names_unionm_sub m1 m2 :
  names (unionm m1 m2) :<=: names m1 :|: names m2.
Proof.
by apply/names_fsubsetP; apply: app_finsupp2_eqv; apply/names_fsubsetP;
rewrite ?fsubsetUl // fsubsetUr.
Qed.

Lemma namesm_unionl m1 m2 : names m1 :<=: names (unionm m1 m2).
Proof.
apply/fsubsetP=> n /namesmP [x m1x nm1x]; apply/namesmP.
by exists x; rewrite ?mem_domm ?unionmE -?mem_domm m1x -?mem_domm //.
Qed.

Lemma namesm_union_disjoint m1 m2 :
  domm m1 :#: domm m2 ->
  names (unionm m1 m2) = names m1 :|: names m2.
Proof.
move=> dis; apply/eqP; rewrite eqEfsubset fsubUset.
rewrite [in names m2 :<=: _]unionmC // !namesm_unionl !andbT.
by rewrite names_unionm_sub.
Qed.

Lemma namesm_filter p m : names (filterm p m) :<=: names m.
Proof.
apply/fsubsetP=> n /namesmP [x mx nmx]; apply/namesmP; exists x.
  by move: mx; apply/fsubsetP/domm_filter.
move: mx nmx; rewrite mem_domm filtermE; case: dommP' => [y|] //=.
by case: ifP => //.
Qed.

Lemma namesm_mkfmapf f ks :
  names (mkfmapf f ks) = names ks :|: names ((fun k => names (f k)) @: ks).
Proof.
congr fsetU; rewrite ?domm_mkfmapf //.
by congr names; apply/eq_in_imfset => x x_ks; rewrite mkfmapfE x_ks.
Qed.

End FMapDecNominalOrdType.

Section MoreFmap.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Implicit Types T S R : renamingOrdType.

Global Instance fmap_of_seq_eqvar T : Equivariant (@fmap_of_seq T).
Proof.
apply/eqvarIf=> /= s xs; apply/eq_fmapR => /= n.
rewrite !fmap_of_seqE; by solve_rename_eq.
Qed.

Global Instance uncurrym_eqvar T S R : Equivariant (@uncurrym T S R).
Proof.
apply/eqvarIf=> /= s m; apply/eq_fmapR=> /= p.
by rewrite !uncurrymE; solve_rename_eq.
Qed.

(* FIXME: Inference of Equivariant breaks if we change the types to be
   decNominalOrdType *)
Global Instance currym_eqvar T S R : Equivariant (@currym T S R).
Proof. rewrite /currym; solve_equivariant'. Qed.

End MoreFmap.
