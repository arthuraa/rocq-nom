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

Section FMapDecNominalOrdType.

Variables (T S : decNominalOrdType).

Implicit Types (m : {fmap T -> S}) (x : T) (y : S).

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Definition fmap_names m :=
  names (domm m) :|: names (codomm m).

Local Instance fmap_names_eqvar : Equivariant fmap_names.
Proof. rewrite /fmap_names; solve_equivariant. Qed.

Lemma fmap_namesP m : minsupp m (fmap_names m).
Proof.
apply/minsupp_eqv=> s; rewrite fdisjointUr; case/andP=> s_dom s_codom.
have mem_dommR x : (x \in domm m) = (rename s x \in domm m).
  rewrite -[in RHS](finsupp_names s_dom) -[LHS](renameT s).
  solve_rename_eq.
have mem_codommR y : (y \in codomm m) = (rename s y \in codomm m).
  rewrite -[in RHS](finsupp_names s_codom) -[LHS](renameT s).
  solve_rename_eq.
apply/eq_fmapR=> x; case eqv: (m x) => [y|] /=; last first.
  by symmetry; apply/dommPn; rewrite -mem_dommR mem_domm eqv.
have -> : rename s x = x.
  apply: finsupp_names; move: s_dom; rewrite ![supp s :#: _]fdisjointC.
  by apply: fdisjoint_trans; apply: bigcup_sup; rewrite // mem_domm eqv.
rewrite eqv; suff ey: rename s y = y by rewrite -[in RHS]ey.
apply: finsupp_names; move: s_codom; rewrite ![supp s :#: _]fdisjointC.
by apply: fdisjoint_trans; apply: bigcup_sup => //; apply/codommP; exists x.
Qed.

#[hnf]
HB.instance Definition _ :=
  Nominal_isDecNominal.Build (FMap.fmap_type T S) fmap_namesP.
#[hnf]
HB.instance Definition _ :=
  DecNominal.copy {fmap T -> S} (FMap.fmap_type T S).

CoInductive fmap_names_spec n m : Prop :=
| PMFreeNamesKey k v of m k = Some v & n \in names k
| PMFreeNamesVal k v of m k = Some v & n \in names v.

Lemma namesmP n m :
  reflect (fmap_names_spec n m) (n \in names m).
Proof.
rewrite /names/=/fmap_names; apply/(iffP idP).
  case/fsetUP; rewrite !namesfsE big_tnth=> /bigcup_finP [i _].
    move: (mem_tnth i (in_tuple (domm m)))=> /dommP [v Pv].
    by apply: PMFreeNamesKey Pv.
  move: (mem_tnth i (in_tuple (domm (invm m))))=> /codommP [x m_x].
  by apply: PMFreeNamesVal m_x.
case=> [k v m_k n_in|k v m_k n_in]; apply/fsetUP.
  have /(tnthP (in_tuple (domm m))) [i i_in]: k \in domm m.
    by rewrite mem_domm m_k.
  left; rewrite namesfsE big_tnth; apply/bigcupP.
  by rewrite {}i_in in n_in; eexists; eauto.
have /(tnthP (in_tuple (domm (invm m)))) [i i_in]: v \in domm (invm m).
  by apply/codommP; eauto.
right; rewrite namesfsE big_tnth; apply/bigcupP.
by rewrite {}i_in in n_in; eexists; eauto.
Qed.

Lemma names_unionm_sub m1 m2 :
  names (unionm m1 m2) :<=: names m1 :|: names m2.
Proof.
by apply/names_fsubsetP; apply: app_finsupp2_eqv; apply/names_fsubsetP;
rewrite ?fsubsetUl // fsubsetUr.
Qed.

Lemma namesm_unionl m1 m2 : fsubset (names m1) (names (unionm m1 m2)).
Proof.
apply/fsubsetP=> n; case/namesmP=> [k v|k v] get_k Pn;
apply/namesmP; have get_k' : unionm m1 m2 k = Some v by rewrite unionmE get_k.
  by eapply PMFreeNamesKey; eauto.
by eapply PMFreeNamesVal; eauto.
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
apply/fsubsetP=> n; case/namesmP=> [k v|k v];
rewrite filtermE; case get_k: (m k)=> [v'|] //=;
case: p=> //= - [?] Pn; subst v'; apply/namesmP.
  by eapply PMFreeNamesKey; eauto.
by eapply PMFreeNamesVal; eauto.
Qed.

Lemma namesm_mkfmapf f ks :
  names (mkfmapf f ks) = names ks :|: names [seq f k | k <- ks].
Proof.
apply/eq_fset=> n; apply/namesmP/fsetUP.
  case=> [k v|k v]; rewrite mkfmapfE; case: ifP=> // in_ks [].
    by move=> _ {v} in_k; left; apply/namessP; eauto.
  move=> <- {v} in_fk; right; apply/namessP; exists (f k)=> //.
  by apply/mapP; eauto.
case=> [] /namessP => [[k in_ks in_k]|[v /mapP [k in_ks -> {v} in_fk]]].
  apply: (@PMFreeNamesKey n _ k (f k))=> //.
  by rewrite mkfmapfE in_ks.
apply: (@PMFreeNamesVal n _ k (f k))=> //.
by rewrite mkfmapfE in_ks.
Qed.

End FMapDecNominalOrdType.

Section MoreFmap.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Implicit Types T S R : decNominalOrdType.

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

Global Instance currym_eqvar T S R : Equivariant (@currym T S R).
Proof. rewrite /currym; solve_equivariant'. Qed.

End MoreFmap.
