import OMAStatements.S_arxiv_2311_03249
import Mathlib

open scoped BigOperators
open Polynomial
open OMA.S_arxiv_2311_03249

namespace EH

noncomputable def poly {F : Type} [Field F] {d : ℕ} (x : Fin d → F) : F[X] :=
  ∑ j, monomial j.val (x j)

lemma coeff_poly {F : Type} [Field F] {d : ℕ} (x : Fin d → F) (i : Fin d) :
    (poly x).coeff i.val = x i := by
  classical
  rw [poly, finsetSum_coeff, Finset.sum_eq_single i]
  · simp
  · intro b hb hbi
    simp [coeff_monomial, show b.val ≠ i.val from fun h => hbi (Fin.ext h)]
  · simp

lemma poly_ne {F : Type} [Field F] {d : ℕ} {x y : Fin d → F} (h : x ≠ y) : poly x - poly y ≠ 0 := by
  intro hxy
  apply h
  funext j
  simpa only [coeff_poly] using congrArg (fun p : F[X] => p.coeff j.val) (sub_eq_zero.mp hxy)

lemma poly_small {F : Type} [Field F] {d : ℕ} (hd : 0 < d) (x y : Fin d → F) :
    (poly x - poly y).natDegree < d := by
  have hb (x : Fin d → F) : (poly x).natDegree ≤ d - 1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [poly, finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro j hj
    simp [coeff_monomial, show j.val ≠ i by omega]
  exact lt_of_le_of_lt (natDegree_sub_le_of_le (hb x) (hb y)) (by omega)

lemma sum_mult {F I : Type} [Field F] [Fintype I] (b : I → F) (hb : Function.Injective b)
    (p : F[X]) : (∑ i, p.rootMultiplicity (b i)) ≤ p.natDegree := by
  classical
  calc
    _ = ∑ i, p.roots.count (b i) := by simp
    _ = ∑ x ∈ Finset.univ.image b, p.roots.count x := by
      rw [Finset.sum_image (fun _ _ _ _ h => hb h)]
    _ ≤ ∑ x ∈ Finset.univ.image b ∪ p.roots.toFinset, p.roots.count x :=
      Finset.sum_le_sum_of_subset Finset.subset_union_left
    _ = ∑ x ∈ p.roots.toFinset, p.roots.count x := by
      symm
      apply Finset.sum_subset Finset.subset_union_right
      intro x hx hn
      exact Multiset.count_eq_zero.mpr (fun hm => hn (Multiset.mem_toFinset.mpr hm))
    _ ≤ _ := by
      rw [Multiset.toFinset_sum_count_eq]
      exact card_roots' p

lemma taylor_low {F : Type} [Field F] (p : F[X]) (hp : p ≠ 0) (b : F) :
    let t := p.rootMultiplicity b
    (taylor b p).coeff t ≠ 0 ∧ ∀ j < t, (taylor b p).coeff j = 0 := by
  dsimp only
  have he : p.rootMultiplicity b = (taylor b p).natTrailingDegree := by
    rw [← rootMultiplicity_eq_natTrailingDegree']
    apply le_antisymm
    · apply (le_rootMultiplicity_iff (show taylor b p ≠ 0 by simpa using hp)).mpr
      have h := pow_rootMultiplicity_dvd p b
      simpa [sub_eq_add_neg] using (map_dvd (taylorAlgHom b) h)
    · apply (le_rootMultiplicity_iff hp).mpr
      have h := pow_rootMultiplicity_dvd (taylor b p) 0
      simpa [taylor_taylor, sub_eq_add_neg] using (map_dvd (taylorAlgHom (-b)) h)
  rw [he]
  exact ⟨coeff_natTrailingDegree_ne_zero.mpr (by simpa using hp),
    fun j hj => coeff_eq_zero_of_lt_natTrailingDegree hj⟩

abbrev Word (F : Type) (d : ℕ) := Fin d → Fin 4 → F
abbrev Shard (F : Type) (d : ℕ) := Fin d → Word F d

def At {F : Type} {d : ℕ} (a : Fin 4) (p : Fin d) (x y : Word F d) : Prop :=
  (∀ j : Fin d, j < p → x j = y j) ∧
  x p a ≠ y p a ∧ ∀ b : Fin 4, b ≠ a → x p b = y p b

def Short {F : Type} {d : ℕ} (a : Fin 4) (x y : Shard F d) : Prop :=
  ∃ l : Fin d → Fin d, (∑ i, (l i).val) ≤ d ∧ ∀ i, At a (l i) (x i) (y i)

noncomputable def enc {F : Type} [Field F] {d : ℕ} (b : Fin d → F) (a : Fin 4)
    (z : Fin d → F) : Shard F d :=
  fun i j c => if c = a then (taylor (b i) (poly z)).coeff j.val else 0

lemma enc_short {F : Type} [Field F] {d : ℕ} (hd : 0 < d) {b : Fin d → F}
    (hb : Function.Injective b) (a : Fin 4) {z w : Fin d → F} (hzw : z ≠ w)
    {x y : Shard F d} (hxy : x - enc b a z = y - enc b a w) : Short a x y := by
  let p := poly z - poly w
  have hp : p ≠ 0 := poly_ne hzw
  have hdeg : p.natDegree < d := poly_small hd z w
  have hs := sum_mult b hb p
  let l (i : Fin d) : Fin d := ⟨p.rootMultiplicity (b i),
    lt_of_le_of_lt (le_trans (Finset.single_le_sum (f := fun j => p.rootMultiplicity (b j))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) hs) hdeg⟩
  refine ⟨l, le_trans hs hdeg.le, fun i => ?_⟩
  have hb' (j : Fin d) (c : Fin 4) :
      x i j c - y i j c = if c = a then (taylor (b i) p).coeff j.val else 0 := by
    have hh := congrArg (fun v : Shard F d => v i j c) hxy
    change x i j c - enc b a z i j c = y i j c - enc b a w i j c at hh
    have hdif : x i j c - y i j c = enc b a z i j c - enc b a w i j c := by
      linear_combination hh
    by_cases h : c = a
    · simpa [h, enc, p] using hdif
    · simpa [h, enc] using hdif
  obtain ⟨hn, hz⟩ := taylor_low p hp (b i)
  refine ⟨fun j hj => funext fun c => sub_eq_zero.mp ?_, ?_, fun c hc => sub_eq_zero.mp ?_⟩
  · rw [hb', hz j.val hj, ite_self]
  · intro he
    have h' := hb' (l i) a
    rw [he, sub_self, if_pos rfl] at h'
    exact hn h'.symm
  · rw [hb', if_neg hc]

lemma dense_short {F : Type} [Field F] [Fintype F] {d q : ℕ} (hd : 0 < d) (hq : Fintype.card F = q)
    {b : Fin d → F} (hb : Function.Injective b) (a : Fin 4) (S : Finset (Shard F d))
    (hS : q ^ (4*d*d-d) < S.card) : ∃ x ∈ S, ∃ y ∈ S, Short a x y := by
  classical
  by_contra hn
  push Not at hn
  have hi : Function.Injective (fun v : S × (Fin d → F) => v.1.val - enc b a v.2) := by
    intro ⟨x,z⟩ ⟨y,w⟩ h
    have hzw : z = w := by
      by_contra hne
      exact hn x x.property y y.property (enc_short hd hb a hne h)
    subst w
    exact Prod.ext (Subtype.ext (sub_left_inj.mp h)) rfl
  have hc := Fintype.card_le_of_injective _ hi
  simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_pi_const, hq, ← pow_mul] at hc
  have hq0 : 0 < q := hq ▸ Fintype.card_pos
  have hm := Nat.mul_lt_mul_of_pos_right hS (pow_pos hq0 d)
  rw [← pow_add, Nat.sub_add_cancel (show d ≤ 4*d*d by nlinarith)] at hm
  exact (not_lt_of_ge hc) hm

abbrev Lens (d : ℕ) := { l : Fin d → Fin d // (∑ i, (l i).val) ≤ d }
abbrev Addr {d : ℕ} (l : Lens d) := Σ i : Fin d, Fin ((l.val i).val+1) × Fin 4
abbrev Profile (F : Type) (d : ℕ) := Σ l : Lens d, Addr l → F

noncomputable def prof {F : Type} {d : ℕ} (l : Lens d) (x : Shard F d) : Profile F d :=
  ⟨l, fun t => x t.1 ⟨t.2.1.val, by have := (l.val t.1).isLt; have := t.2.1.isLt; omega⟩ t.2.2⟩

lemma card_profile {F : Type} [Fintype F] {d q : ℕ} (hF : Fintype.card F = q)
    (hdq : d ≤ q) (hq : 1 ≤ q) : Fintype.card (Profile F d) ≤ q^(9*d) := by
  classical
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : Lens d, q^(8*d) := by
      apply Finset.sum_le_sum
      intro l _
      change Fintype.card (Addr l → F) ≤ _
      rw [Fintype.card_fun, hF]
      apply Nat.pow_le_pow_right hq
      rw [Fintype.card_sigma]
      simp only [Fintype.card_prod, Fintype.card_fin]
      rw [← Finset.sum_mul, Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      have he := l.property
      omega
    _ = Fintype.card (Lens d) * q^(8*d) := by simp
    _ ≤ q^d * q^(8*d) := by
      gcongr
      have hl := Fintype.card_le_of_injective _ (Subtype.val_injective (p := fun l : Fin d → Fin d => (∑ i, (l i).val) ≤ d))
      exact hl.trans (by simpa using Nat.pow_le_pow_left hdq d)
    _ = _ := by rw [← pow_add]; congr 1; omega

lemma profile_rect {F : Type} {d : ℕ} (a : Fin 4) (l : Lens d) (x y x' y' : Shard F d)
    (hx : prof l x' = prof l x) (hy : prof l y' = prof l y)
    (hh : ∀ i, At a (l.val i) (x i) (y i)) : Short a x' y' := by
  have he (u v : Shard F d) (h : prof l u = prof l v) (i j : Fin d) (hj : j ≤ l.val i) (c : Fin 4) : u i j c = v i j c := by
    have hp := (Sigma.mk.inj_iff.mp h).2
    have hn := eq_of_heq hp
    exact congrFun hn ⟨i,⟨j.val, by change j.val ≤ (l.val i).val at hj; omega⟩,c⟩
  refine ⟨l.val, l.property, fun i => ?_⟩
  obtain ⟨h0,h1,h2⟩ := hh i
  refine ⟨fun j hj => funext fun c => ?_, ?_, fun c hc => ?_⟩
  · rw [he x' x hx i j hj.le c, he y' y hy i j hj.le c, h0 j hj]
  · simpa only [he x' x hx i _ le_rfl a, he y' y hy i _ le_rfl a] using h1
  · rw [he x' x hx i _ le_rfl c, he y' y hy i _ le_rfl c, h2 c hc]

lemma rectangle {F : Type} [Fintype F] {d q : ℕ} (hF : Fintype.card F = q)
    (hdq : d ≤ q) (hq : 2 ≤ q) (hd : 3 ≤ d)
    {a : Fin 4} (dense : ∀ X : Finset (Shard F d), q^(4*d*d-d) < X.card →
      ∃ x ∈ X, ∃ y ∈ X, Short a x y) (S : Finset (Shard F d)) (hs : q^(4*d*d-d+1) < S.card) :
    ∃ U V : Finset (Shard F d), U ⊆ S ∧ V ⊆ S ∧ q^(4*d*d-11*d) ≤ U.card ∧
      q^(4*d*d-11*d) ≤ V.card ∧ ∀ x ∈ U, ∀ y ∈ V, Short a x y := by
  classical
  let C (p : Profile F d) := S.filter (fun x => prof p.1 x = p)
  let L : Finset (Profile F d) := Finset.univ.filter (fun p => (C p).card < q^(4*d*d-11*d))
  let X := S \ L.biUnion C
  have hL : (L.biUnion C).card ≤ q^(4*d*d-d) := by
    calc
      _ ≤ ∑ p ∈ L, (C p).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ L, q^(4*d*d-11*d) := Finset.sum_le_sum (fun p hp => (Finset.mem_filter.mp hp).2.le)
      _ = L.card * q^(4*d*d-11*d) := by simp
      _ ≤ q^(9*d) * q^(4*d*d-11*d) := by
        gcongr
        exact (Finset.card_le_univ L).trans (card_profile hF hdq (by omega))
      _ ≤ _ := by
        rw [← pow_add]
        apply Nat.pow_le_pow_right (by omega)
        have hh : 11*d ≤ 4*d*d := by nlinarith
        omega
  have hX : q^(4*d*d-d) < X.card := by
    rw [pow_succ] at hs
    have hh : q^(4*d*d-d)+q^(4*d*d-d) ≤ q^(4*d*d-d)*q := by
      rw [← Nat.mul_two]
      gcongr
    have hsub : L.biUnion C ⊆ S := by
      intro x hx
      obtain ⟨p,hp,hx⟩ := Finset.mem_biUnion.mp hx
      exact (Finset.mem_filter.mp hx).1
    have hcard : X.card = S.card - (L.biUnion C).card := Finset.card_sdiff_of_subset hsub
    omega
  obtain ⟨x,hx,y,hy,l,hl,hh⟩ := dense X hX
  let t : Lens d := ⟨l,hl⟩
  have hc (z : Shard F d) (hz : z ∈ X) : q^(4*d*d-11*d) ≤ (C (prof t z)).card := by
    by_contra! h
    exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_biUnion.mpr
      ⟨prof t z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩,
        Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hz).1, rfl⟩⟩)
  refine ⟨C (prof t x), C (prof t y), Finset.filter_subset _ _, Finset.filter_subset _ _, hc x hx, hc y hy, ?_⟩
  intro x' hx' y' hy'
  exact profile_rect a t x y x' y' (Finset.mem_filter.mp hx').2 (Finset.mem_filter.mp hy').2 hh

lemma containers {A : Type} [DecidableEq A] {R : A → A → Prop} {K B : ℕ}
    (step : ∀ S : Finset A, K < S.card → ∃ U V : Finset A, U ⊆ S ∧ V ⊆ S ∧
      B ≤ U.card ∧ B ≤ V.card ∧ ∀ x ∈ U, ∀ y ∈ V, R x y) (S : Finset A) (k : ℕ)
    (hs : S.card ≤ k * B) :
    ∃ P : Finset (Finset A), P.card ≤ 2^k ∧ (∀ T ∈ P, T.card ≤ K) ∧
      ∀ T ⊆ S, (∀ x ∈ T, ∀ y ∈ T, ¬ R x y) → ∃ W ∈ P, T ⊆ W := by
  induction k generalizing S with
  | zero =>
    have hS : S = ∅ := Finset.card_eq_zero.mp (by simpa using hs)
    refine ⟨{S}, by simp, ?_, fun T hT _ => ⟨S, by simp, hT⟩⟩
    simp [hS]
  | succ k ih =>
    by_cases h : S.card ≤ K
    · refine ⟨{S}, by simpa using (Nat.one_le_pow (k+1) 2 (by decide)), ?_, fun T hT _ => ⟨S, by simp, hT⟩⟩
      simpa using h
    · obtain ⟨U,V,hU,hV,hUb,hVb,hR⟩ := step S (lt_of_not_ge h)
      have hb (W : Finset A) (hw : W ⊆ S) (hwb : B ≤ W.card) : (S \ W).card ≤ k * B := by
        rw [Finset.card_sdiff_of_subset hw]
        rw [Nat.succ_mul] at hs
        omega
      obtain ⟨P,hP,hPK,hPS⟩ := ih (S \ U) (hb U hU hUb)
      obtain ⟨Q,hQ,hQK,hQS⟩ := ih (S \ V) (hb V hV hVb)
      refine ⟨P ∪ Q, ?_, ?_, ?_⟩
      · calc
          _ ≤ P.card + Q.card := Finset.card_union_le _ _
          _ ≤ 2^k + 2^k := Nat.add_le_add hP hQ
          _ = _ := by rw [pow_succ]; omega
      · intro T ht
        rcases Finset.mem_union.mp ht with ht | ht
        · exact hPK T ht
        · exact hQK T ht
      · intro T hT hRT
        by_cases hu : ∃ x ∈ T, x ∈ U
        · obtain ⟨x,hxt,hxu⟩ := hu
          obtain ⟨W,hW,hTW⟩ := hQS T (fun y hy => Finset.mem_sdiff.mpr
            ⟨hT hy, fun hv => hRT x hxt y hy (hR x hxu y hv)⟩) hRT
          exact ⟨W, Finset.mem_union_right _ hW, hTW⟩
        · obtain ⟨W,hW,hTW⟩ := hPS T (fun y hy => Finset.mem_sdiff.mpr
            ⟨hT hy, fun hv => hu ⟨y,hy,hv⟩⟩) hRT
          exact ⟨W, Finset.mem_union_left _ hW, hTW⟩

def Rel {F : Type} {d : ℕ} (a : Fin 4) (x y : Word F d) : Prop := ∃ p, At a p x y

lemma rel_symm {F : Type} {d : ℕ} {a : Fin 4} {x y : Word F d} (h : Rel a x y) : Rel a y x := by
  obtain ⟨p, hp, h, he⟩ := h
  exact ⟨p, fun j hj => (hp j hj).symm, Ne.symm h, fun b hb => (he b hb).symm⟩

lemma rel_unique {F : Type} {d : ℕ} {a b : Fin 4} {x y : Word F d}
    (h : Rel a x y) (h' : Rel b x y) : a = b := by
  obtain ⟨p, hp, h, he⟩ := h
  obtain ⟨q, hq, h', he'⟩ := h'
  rcases lt_trichotomy p q with hpq | rfl | hqp
  · exact (h (congrFun (hq p hpq) a)).elim
  · by_contra hab
    exact h (he' a hab)
  · exact (h' (congrFun (hp q hqp) b)).elim

lemma rel_no_tri {F : Type} {d : ℕ} {a b c : Fin 4} {x y z : Word F d}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hxy : Rel a x y) (hyz : Rel b y z) (hzx : Rel c z x) : False := by
  obtain ⟨p, hp, hpa, hpb⟩ := hxy
  obtain ⟨q, hq, hqb, hqc⟩ := hyz
  obtain ⟨r, hr, hrc, hra⟩ := hzx
  by_cases hpq : p ≤ q
  · by_cases hpr : p ≤ r
    · apply hpa
      trans z p a
      · exact (if h : p = r then h ▸ (hra a hac).symm else
          congrFun (hr p (lt_of_le_of_ne hpr h)).symm a)
      · exact (if h : p = q then h ▸ (hqc a hab).symm else
          congrFun (hq p (lt_of_le_of_ne hpq h)).symm a)
    · have h1 : r < p := lt_of_not_ge hpr
      exact hrc (congrFun ((hq r (lt_of_lt_of_le h1 hpq)).symm.trans (hp r h1).symm) c)
  · have h1 : q < p := lt_of_not_ge hpq
    by_cases hqr : q ≤ r
    · apply hqb
      trans x q b
      · exact congrFun (hp q h1).symm b
      · exact (if h : q = r then h ▸ (hra b hbc).symm else
          congrFun (hr q (lt_of_le_of_ne hqr h)).symm b)
    · have h2 : r < q := lt_of_not_ge hqr
      exact hrc (congrFun ((hq r h2).symm.trans (hp r (lt_trans h2 h1)).symm) c)

abbrev Idx (m : ℕ) := Fin 4 → Fin m
abbrev Host (F : Type) (m : ℕ) := Idx m → Word F (m^3)

noncomputable def idxEquiv (m : ℕ) : (Fin 3 → Fin m) ≃ Fin (m^3) :=
  (Fintype.equivFin _).trans (finCongr (by simp))

noncomputable def strip {F : Type} {m : ℕ} (a : Fin 4) (j : Fin m) (x : Host F m) : Shard F (m^3) :=
  fun i => x (Fin.insertNth a j ((idxEquiv m).symm i))

lemma strip_inj {F : Type} {m : ℕ} (a : Fin 4) :
    Function.Injective (fun x : Host F m => fun j : Fin m => strip a j x) := by
  intro x y h
  funext i
  have he := congrFun (congrFun h (i a)) ((idxEquiv m) (Fin.removeNth a i))
  simpa [strip] using he

def Cert {F : Type} {m : ℕ} (a : Fin 4) (x y : Host F m) : Prop :=
  ∃ j : Fin m, ∀ i : Idx m, i a = j → Rel a (x i) (y i)

lemma cert_strip {F : Type} {m : ℕ} (a : Fin 4) (j : Fin m) (x y : Host F m)
    (h : ∀ i : Fin (m^3), Rel a (strip a j x i) (strip a j y i)) : Cert a x y := by
  refine ⟨j, fun i hi => ?_⟩
  subst j
  simpa [strip] using h ((idxEquiv m) (Fin.removeNth a i))

lemma cert_symm {F : Type} {m : ℕ} {a : Fin 4} {x y : Host F m} (h : Cert a x y) : Cert a y x := by
  obtain ⟨j,hj⟩ := h
  exact ⟨j, fun i hi => rel_symm (hj i hi)⟩

lemma cert_ne {F : Type} {m : ℕ} {a : Fin 4} {x y : Host F m} (h : Cert a x y) : x ≠ y := by
  rintro rfl
  obtain ⟨j,hj⟩ := h
  obtain ⟨p,_,hn,_⟩ := hj (fun _ => j) rfl
  exact hn rfl

lemma cert_unique {F : Type} {m : ℕ} {a b : Fin 4} {x y : Host F m}
    (ha : Cert a x y) (hb : Cert b x y) : a = b := by
  by_contra hne
  obtain ⟨j,hj⟩ := ha
  obtain ⟨k,hk⟩ := hb
  let i : Idx m := fun z => if z = a then j else k
  exact hne (rel_unique (hj i (by simp [i])) (hk i (by simp [i, Ne.symm hne])))

lemma cert_no_tri {F : Type} {m : ℕ} {x y z : Host F m}
    (hxy : Cert 0 x y) (hyz : Cert 1 y z) (hzx : Cert 2 z x) : False := by
  obtain ⟨j,hj⟩ := hxy
  obtain ⟨k,hk⟩ := hyz
  obtain ⟨l,hl⟩ := hzx
  let i : Idx m := fun a => if a = 0 then j else if a = 1 then k else l
  exact rel_no_tri (by decide) (by decide) (by decide)
    (hj i (by simp [i])) (hk i (by simp [i])) (hl i (by simp [i]))

noncomputable def col {F : Type} {m : ℕ} (x y : Host F m) : Fin 4 := by
  classical
  exact if h : ∃ a, Cert a x y then h.choose else 3

lemma cert_col {F : Type} {m : ℕ} {a : Fin 4} {x y : Host F m}
    (h : Cert a x y) : col x y = a := by
  classical
  rw [col, dif_pos ⟨a, h⟩]
  exact cert_unique ((show ∃ b, Cert b x y from ⟨a,h⟩).choose_spec) h

lemma col_cert {F : Type} {m : ℕ} {a : Fin 4} {x y : Host F m}
    (ha : a ≠ 3) (h : col x y = a) : Cert a x y := by
  classical
  unfold col at h
  split at h
  next hh => exact h ▸ hh.choose_spec
  next hh => exact (ha h.symm).elim

lemma col_symm {F : Type} {m : ℕ} (x y : Host F m) : col x y = col y x := by
  classical
  by_cases h : ∃ a, Cert a x y
  · obtain ⟨a, ha⟩ := h
    rw [cert_col ha, cert_col (cert_symm ha)]
  · have h' : ¬ ∃ a, Cert a y x := by
      rintro ⟨a, ha⟩
      exact h ⟨a, cert_symm ha⟩
    rw [col, col, dif_neg h, dif_neg h']

def pat : EdgeColoring 3 3 := fun u v =>
  if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then 0 else
  if (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) then 1 else 2

lemma pat_symm : IsSymmetric pat := by unfold IsSymmetric; decide

lemma pat_every : UsesEveryColor pat := by unfold UsesEveryColor; decide

lemma no_pat {F : Type} {m n : ℕ} (f : Fin n → Host F m) :
    ¬ ContainsPattern (fun x y => col (f x) (f y)) pat := by
  rintro ⟨e, he⟩
  have h01 := he 0 1 (by decide)
  have h12 := he 1 2 (by decide)
  have h20 := he 2 0 (by decide)
  change (col (f (e 0)) (f (e 1))).val = 0 at h01
  change (col (f (e 1)) (f (e 2))).val = 1 at h12
  change (col (f (e 2)) (f (e 0))).val = 2 at h20
  exact cert_no_tri (col_cert (by decide) (Fin.ext h01))
    (col_cert (by decide) (Fin.ext h12)) (col_cert (by decide) (Fin.ext h20))

noncomputable def box {F : Type} [Fintype F] {m : ℕ} (a : Fin 4)
    (D : Fin m → Finset (Shard F (m^3))) : Finset (Host F m) := by
  classical
  exact Finset.univ.filter (fun x => ∀ j, strip a j x ∈ D j)

lemma card_box {F : Type} [Fintype F] {m K : ℕ} (a : Fin 4)
    (D : Fin m → Finset (Shard F (m^3))) (hD : ∀ j, (D j).card ≤ K) :
    (box a D).card ≤ K^m := by
  classical
  let g (x : box a D) (j : Fin m) : D j :=
    ⟨strip a j x.val, (Finset.mem_filter.mp x.property).2 j⟩
  have hg : Function.Injective g := by
    intro x y h
    apply Subtype.ext
    apply strip_inj a
    exact funext fun j => congrArg (fun w : (i : Fin m) → D i => (w j).val) h
  have h := Fintype.card_le_of_injective g hg
  simp only [Fintype.card_pi, Fintype.card_coe] at h
  exact h.trans (by simpa using Finset.prod_le_prod (s := Finset.univ) (fun _ _ => Nat.zero_le _) (fun j _ => hD j))

noncomputable def boxes {F : Type} [Fintype F] {m : ℕ} (a : Fin 4)
    (P : Finset (Finset (Shard F (m^3)))) : Finset (Finset (Host F m)) := by
  classical
  exact Finset.univ.image (fun D : Fin m → P => box a (fun j => (D j).val))

lemma boxes_small {F : Type} [Fintype F] {m K : ℕ} (a : Fin 4)
    (P : Finset (Finset (Shard F (m^3)))) (hP : ∀ U ∈ P, U.card ≤ K)
    (S : Finset (Host F m)) (hS : S ∈ boxes a P) : S.card ≤ K^m := by
  classical
  unfold boxes at hS
  obtain ⟨D,_,hD⟩ := Finset.mem_image.mp hS
  rw [← hD]
  exact card_box a _ (fun j => hP _ (D j).property)

lemma card_boxes {F : Type} [Fintype F] {m : ℕ} (a : Fin 4)
    (P : Finset (Finset (Shard F (m^3)))) : (boxes (m:=m) a P).card ≤ P.card^m := by
  classical
  exact Finset.card_image_le.trans (by simp)

lemma card_host {F : Type} [Fintype F] {m q : ℕ} (hF : Fintype.card F = q) :
    Fintype.card (Host F m) = q^(4*(m^3)*(m^3)*m) := by
  simp only [Fintype.card_fun, Fintype.card_fin, hF, ← pow_mul]
  congr 1
  ring

lemma box_cover {F : Type} [Fintype F] {m n N : ℕ} (a : Fin 4)
    (P : Finset (Finset (Shard F (m^3)))) (R : Shard F (m^3) → Shard F (m^3) → Prop)
    (hP : ∀ S : Finset (Shard F (m^3)), (∀ x ∈ S, ∀ y ∈ S, ¬ R x y) → ∃ U ∈ P, S ⊆ U)
    (f : Fin N → Host F m) (e : Fin n ↪ Fin N)
    (h : ∀ j i k, ¬ R (strip a j (f (e i))) (strip a j (f (e k)))) :
    ∃ W ∈ boxes a P, ∀ i, f (e i) ∈ W := by
  classical
  have hW (j : Fin m) : ∃ U ∈ P, ∀ i : Fin n, strip a j (f (e i)) ∈ U := by
    let S := Finset.univ.image (fun i : Fin n => strip a j (f (e i)))
    obtain ⟨U,hU,hSU⟩ := hP S (by
      intro x hx y hy
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hy
      exact h j i k)
    exact ⟨U,hU,fun i => hSU (Finset.mem_image.mpr ⟨i, Finset.mem_univ _,rfl⟩)⟩
  choose D hD hmem using hW
  refine ⟨box a D, ?_, fun i => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => hmem j i⟩⟩
  exact Finset.mem_image.mpr ⟨fun j => ⟨D j,hD j⟩, Finset.mem_univ _, rfl⟩

noncomputable def bad {A : Type} [Fintype A] {N n : ℕ} (W : Finset A) (e : Fin n ↪ Fin N) : Finset (Fin N → A) := by
  classical
  exact Finset.univ.filter (fun f => ∀ i, f (e i) ∈ W)

lemma card_bad {A : Type} [Fintype A] {N n : ℕ} (W : Finset A) (e : Fin n ↪ Fin N) :
    (bad W e).card ≤ W.card^n * (Fintype.card A)^(N-n) := by
  classical
  let T : Finset (Fin N) := Finset.univ.map e
  let U : Finset (Fin N) := Tᶜ
  have hT : T.card = n := by simp [T]
  have hU : U.card = N - n := by simp [U, Finset.card_compl, hT]
  let g (f : bad W e) : (Fin n → W) × (U → A) :=
    (fun i => ⟨f.val (e i), (Finset.mem_filter.mp f.property).2 i⟩, fun j => f.val j.val)
  have hg : Function.Injective g := by
    intro f f' h
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ T
    · obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
      exact congrArg (fun v : (Fin n → W) × (U → A) => (v.1 j).val) h
    · exact congrArg (fun v : (Fin n → W) × (U → A) => v.2 ⟨i,Finset.mem_compl.mpr hi⟩) h
  simpa [hU, Fintype.card_fun] using Fintype.card_le_of_injective g hg

lemma avoid {A : Type} [Fintype A] {q N n v u L : ℕ} (hq : 4 < q)
    (hn : 0 < n) (hNn : n ≤ N) (hN : N = q^L) (hc : Fintype.card A = q^v) (hv : u+L+2 ≤ v)
    (W : Fin 4 → Finset (Finset A)) (hW : ∀ a, (W a).card ≤ q^n)
    (hsmall : ∀ a S, S ∈ W a → S.card ≤ q^u) :
    ∃ f : Fin N → A, ∀ a, ∀ S ∈ W a, ∀ e : Fin n ↪ Fin N, ∃ i, f (e i) ∉ S := by
  classical
  let T := Finset.univ.biUnion (fun a : Fin 4 => (W a).biUnion
    (fun S => Finset.univ.biUnion (fun e : Fin n ↪ Fin N => bad S e)))
  have hsmallT (a : Fin 4) (S : Finset A) (hS : S ∈ W a) :
      (Finset.univ.biUnion (fun e : Fin n ↪ Fin N => bad S e)).card ≤
        q^(L*n+u*n+v*(N-n)) := by
    have hem : Fintype.card (Fin n ↪ Fin N) ≤ N^n := by
      simpa [Fintype.card_fun] using Fintype.card_le_of_injective
        (fun e : Fin n ↪ Fin N => e.toFun) Function.Embedding.coe_injective
    calc
      _ ≤ ∑ e : Fin n ↪ Fin N, (bad S e).card := Finset.card_biUnion_le
      _ ≤ ∑ _ : Fin n ↪ Fin N, q^(u*n+v*(N-n)) := by
        apply Finset.sum_le_sum
        intro e he
        refine (card_bad S e).trans ?_
        rw [hc, pow_add, pow_mul, pow_mul]
        gcongr
        exact hsmall a S hS
      _ = Fintype.card (Fin n ↪ Fin N) * q^(u*n+v*(N-n)) := by simp
      _ ≤ N^n * q^(u*n+v*(N-n)) := Nat.mul_le_mul_right _ hem
      _ = _ := by simp only [hN, ← pow_mul, ← pow_add]; congr 1; omega
  have hlargeT : T.card ≤ 4 * q^(n+L*n+u*n+v*(N-n)) := by
    refine Finset.card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ a : Fin 4, q^(n+L*n+u*n+v*(N-n)) := by
        apply Finset.sum_le_sum
        intro a ha
        refine Finset.card_biUnion_le.trans ?_
        calc
          _ ≤ ∑ _ ∈ W a, q^(L*n+u*n+v*(N-n)) := Finset.sum_le_sum (hsmallT a)
          _ = (W a).card * q^(L*n+u*n+v*(N-n)) := by simp
          _ ≤ q^n * q^(L*n+u*n+v*(N-n)) := Nat.mul_le_mul_right _ (hW a)
          _ = _ := by rw [← pow_add]; congr 1; omega
      _ = _ := by simp
  have hexp : n+L*n+u*n+v*(N-n)+1 ≤ v*N := by
    have h1 := Nat.mul_le_mul_right n hv
    have h2 : v*n + v*(N-n) = v*N := by rw [← Nat.mul_add, Nat.add_sub_of_le hNn]
    rw [Nat.add_mul, Nat.add_mul, two_mul] at h1
    omega
  have hT : T.card < (Finset.univ : Finset (Fin N → A)).card := by
    rw [Finset.card_univ,Fintype.card_pi_const,hc, ← pow_mul]
    refine lt_of_le_of_lt hlargeT (lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by omega) hexp))
    rw [pow_succ, mul_comm 4]
    exact Nat.mul_lt_mul_of_pos_left hq (pow_pos (by omega) _)
  obtain ⟨f,_,hf⟩ := Finset.exists_mem_notMem_of_card_lt_card hT
  refine ⟨f, fun a S hs e => ?_⟩
  by_contra! he
  exact hf (Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,Finset.mem_biUnion.mpr
    ⟨S,hs,Finset.mem_biUnion.mpr ⟨e,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩⟩⟩)

lemma numeric {q m L : ℕ} (hL : 13 ≤ L) (hm : m = 2*L+8) (hq : m^3 ≤ q) :
    let d := m^3
    (4*d*d-d+1)*m + L*d + 2 ≤ 4*d*d*m ∧
    (2^q^(11*d))^m ≤ q^(q^(12*d)) ∧ (q^(11*d))*q^(4*d*d-11*d) = q^(4*d*d) := by
  dsimp only
  set d := m^3 with hd
  have hm' : 2 ≤ m := by omega
  have hd' : 3 ≤ d := by calc
    3 ≤ 2^3 := by decide
    _ ≤ d := Nat.pow_le_pow_left hm' _
  have hdq : 2 ≤ q := by omega
  refine ⟨?_,?_,?_⟩
  · have hdd : d ≤ 4*d*d := by nlinarith
    have hm1 : L*d + 2 ≤ (d-1)*m := by
      have h1 : d-1 ≥ 1 := by omega
      have h2 : d ≤ 2*(d-1) := by omega
      have h3 := Nat.mul_le_mul_left L h2
      have h4 := Nat.mul_le_mul_right 8 h1
      rw [hm, Nat.mul_add, ← Nat.mul_assoc]
      nlinarith
    have he : 4*d*d-d+1+(d-1) = 4*d*d := by omega
    calc
      _ ≤ (4*d*d-d+1)*m + (d-1)*m := by omega
      _ = _ := by rw [← Nat.add_mul,he]
  · rw [← pow_mul]
    apply (Nat.pow_le_pow_left hdq _).trans
    apply Nat.pow_le_pow_right (by omega)
    rw [show 12*d = 11*d+d by omega, pow_add]
    gcongr
    have hmd : m ≤ d := by simpa [hd] using Nat.pow_le_pow_right (show 1 ≤ m by omega) (show 1 ≤ 3 by decide)
    exact (hmd.trans hq).trans (by simpa using (Nat.pow_le_pow_right (show 1 ≤ q by omega) (show 1 ≤ d by omega)))
  · rw [← pow_add]
    congr 1
    have h : 11*d ≤ 4*d*d := by nlinarith
    omega

set_option maxHeartbeats 2000000 in
lemma counter {q m L : ℕ} (hL : 13 ≤ L) (hm : m = 2*L+8) (hq : m^3 ≤ q)
    (hq4 : 4 < q) (hpr : q.Prime) :
    let N := q^(L*m^3)
    let n := q^(12*m^3)
    ∃ f : Fin N → Host (ZMod q) m,
      ∀ a (e : Fin n ↪ Fin N), ∃ i j, Cert a (f (e i)) (f (e j)) := by
  classical
  let : Fact q.Prime := ⟨hpr⟩
  let : NeZero q := ⟨by omega⟩
  dsimp only
  let d := m^3
  let N := q^(L*d)
  let n := q^(12*d)
  let u := (4*d*d-d+1)*m
  let v := 4*d*d*m
  change ∃ f : Fin N → Host (ZMod q) m, ∀ a (e : Fin n ↪ Fin N), ∃ i j, Cert a (f (e i)) (f (e j))
  have hd : 3 ≤ d := (by decide : 3 ≤ 2^3).trans (Nat.pow_le_pow_left (show 2 ≤ m by omega) _)
  have hF : Fintype.card (ZMod q) = q := ZMod.card q
  let g : ZMod q ≃ Fin q := (Fintype.equivFin _).trans (finCongr hF)
  let b : Fin d → ZMod q := g.symm ∘ Fin.castLE hq
  have hb : Function.Injective b := g.symm.injective.comp (Fin.castLE_injective hq)
  obtain ⟨hnum,hnum',hmul⟩ := numeric hL hm hq
  have hshard : (Finset.univ : Finset (Shard (ZMod q) d)).card = q^(4*d*d) := by
    simp only [Finset.card_univ, Fintype.card_pi_const, hF, ← pow_mul]
  have hp (a : Fin 4) : ∃ P : Finset (Finset (Shard (ZMod q) d)),
      P.card ≤ 2^(q^(11*d)) ∧ (∀ T ∈ P, T.card ≤ q^(4*d*d-d+1)) ∧
      ∀ T : Finset (Shard (ZMod q) d), (∀ x ∈ T, ∀ y ∈ T, ¬ Short a x y) → ∃ W ∈ P, T ⊆ W := by
    obtain ⟨P,hP,hs,hcover⟩ := containers
      (rectangle hF hq (by omega) hd (dense_short (by omega) hF hb a)) Finset.univ (q^(11*d))
      (le_of_eq (hshard.trans hmul.symm))
    exact ⟨P,hP,hs,fun T hT => hcover T (Finset.subset_univ _) hT⟩
  choose P hP hs hcover using hp
  let W (a : Fin 4) := boxes a (P a)
  have hw (a : Fin 4) : (W a).card ≤ q^n := (card_boxes a (P a)).trans
    ((Nat.pow_le_pow_left (hP a) m).trans hnum')
  have hsmall (a : Fin 4) (S : Finset (Host (ZMod q) m)) (hS : S ∈ W a) : S.card ≤ q^u := by
    change S.card ≤ q^((4*d*d-d+1)*m)
    rw [pow_mul]
    exact boxes_small a (P a) (hs a) S hS
  have hnN : n ≤ N := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right d (by omega))
  obtain ⟨f,hf⟩ := avoid (N:=N) (n:=n) (v:=v) (u:=u) (L:=L*d) hq4
    (show 0 < n from pow_pos (by omega) _) hnN rfl (card_host hF) hnum W hw hsmall
  refine ⟨f, fun a e => ?_⟩
  by_contra! h
  obtain ⟨S,hS,hmS⟩ := box_cover a (P a) (Short a) (hcover a) f e (by
    intro j i k hj
    obtain ⟨l,_,hl⟩ := hj
    exact h i k (cert_strip a j _ _ (fun z => ⟨l z, hl z⟩)))
  obtain ⟨i,hi⟩ := hf a S hS e
  exact hi (hmS i)

lemma final_arith {q L d : ℕ} {ε C : ℝ} (hq : 4 < q) (hd : 1 ≤ d)
    (hεL : 13 ≤ (L:ℝ)*ε) (hC : 0 < C) (hqC : 1/C ≤ (q:ℝ)) :
    ((q^(12*d) : ℕ) : ℝ) ≤ C * ((q^(L*d) : ℕ) : ℝ)^ε := by
  have hq0 : (0:ℝ) ≤ q := by positivity
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hqC' : (1:ℝ) ≤ C * q := by
    rw [mul_comm]
    exact (div_le_iff₀ hC).mp hqC
  have hdq : (q : ℝ) ≤ (q:ℝ)^d := by
    simpa using pow_le_pow_right₀ hq1 hd
  have hh : ((q^(13*d) : ℕ) : ℝ) ≤ ((q^(L*d) : ℕ) : ℝ)^ε := by
    push_cast
    rw [← Real.rpow_natCast_mul hq0, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hq1
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hεL (show (0:ℝ) ≤ d by positivity)]
  calc
    _ ≤ (C * (q:ℝ)^d) * ((q^(12*d) : ℕ) : ℝ) := by
      apply le_mul_of_one_le_left (by positivity)
      exact hqC'.trans (mul_le_mul_of_nonneg_left hdq hC.le)
    _ = C * ((q^(13*d) : ℕ) : ℝ) := by
      push_cast
      rw [mul_assoc, ← pow_add]
      congr 2
      omega
    _ ≤ _ := mul_le_mul_of_nonneg_left hh hC.le

lemma subset_embedding {N n : ℕ} (S : Finset (Fin N)) (hS : n ≤ S.card) :
    ∃ e : Fin n ↪ Fin N, ∀ i, e i ∈ S := by
  classical
  let g : S ≃ Fin S.card := (Fintype.equivFin S).trans (finCongr (by simp))
  let e' (i : Fin n) : S := g.symm (Fin.castLE hS i)
  have hi : Function.Injective e' := g.symm.injective.comp (Fin.castLE_injective hS)
  exact ⟨⟨fun i => (e' i).val, Subtype.val_injective.comp hi⟩, fun i => (e' i).property⟩

lemma prime_bounds {ε C : ℝ} (hε : 0 < ε) :
    ∃ L q : ℕ, 13 ≤ L ∧ 13 ≤ (L:ℝ)*ε ∧ 4 < q ∧ (2*L+8)^3 ≤ q ∧
      1/C ≤ (q:ℝ) ∧ q.Prime := by
  obtain ⟨L,hL⟩ := exists_nat_gt (max 13 (13/ε))
  have hL2 : 13 / ε < (L:ℝ) := lt_of_le_of_lt (le_max_right _ _) hL
  have hL3 : (13:ℝ) < L := lt_of_le_of_lt (le_max_left _ _) hL
  obtain ⟨B,hB⟩ := exists_nat_gt (1/C)
  obtain ⟨q,hq,hprime⟩ := Nat.exists_infinite_primes (max B ((2*L+8)^3))
  have hq1 : (2*L+8)^3 ≤ q := (le_max_right _ _).trans hq
  have hq2 : 4 < q := lt_of_lt_of_le (show 4 < (2*L+8)^3 from
    lt_of_lt_of_le (by decide : 4 < 8^3) (Nat.pow_le_pow_left (by omega) 3)) hq1
  exact ⟨L,q,by exact_mod_cast hL3.le, ((div_lt_iff₀ hε).mp hL2).le,
    hq2,hq1,hB.le.trans (by exact_mod_cast (le_max_left _ _).trans hq),hprime⟩

end EH

set_option maxHeartbeats 2000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2311_03249.main) := by
  intro hh
  obtain ⟨ε,C,hε,hC,h⟩ := hh 3 3 4 (by decide) (by decide) (by decide)
    EH.pat EH.pat_symm EH.pat_every
  obtain ⟨L,q,hL,hεL,hq,hqm,hqC,hpr⟩ := EH.prime_bounds (C:=C) hε
  let m := 2*L+8
  let d := m^3
  let N := q^(L*d)
  let n := q^(12*d)
  have hd : 1 ≤ d := show 0 < m^3 from pow_pos (by dsimp [m]; omega) 3
  have hN : 3 ≤ N := by
    have he : 1 ≤ L*d := Nat.mul_pos (by omega) (by omega)
    exact (show 3 ≤ q by omega).trans (by simpa [N] using Nat.pow_le_pow_right (show 1 ≤ q by omega) he)
  obtain ⟨f,hf⟩ := EH.counter hL (m:=m) rfl hqm hq hpr
  change Fin N → EH.Host (ZMod q) m at f
  change ∀ a (e : Fin n ↪ Fin N), ∃ i j, EH.Cert a (f (e i)) (f (e j)) at hf
  obtain ⟨S, ⟨a,ha⟩, hS⟩ := h N hN (fun u v => EH.col (f u) (f v))
    (fun u v => EH.col_symm _ _) (EH.no_pat f)
  have hs : n ≤ S.card := by
    exact_mod_cast (EH.final_arith (d:=d) hq hd hεL hC hqC).trans hS
  obtain ⟨e,he⟩ := EH.subset_embedding S hs
  obtain ⟨i,j,hij⟩ := hf a e
  have hne : e i ≠ e j := fun heq => EH.cert_ne hij (congrArg f heq)
  exact ha (e i) (he i) (e j) (he j) hne (EH.cert_col hij)
