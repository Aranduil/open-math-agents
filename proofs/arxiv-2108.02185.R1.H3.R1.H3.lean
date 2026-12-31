import OMAReductions.R_arxiv_2108_02185_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_arxiv_2108_02185_R1_H3_R1_H3

open Finset Matrix OMA.S_arxiv_2108_02185

abbrev Coord (n d : ℕ) := Fin n × Fin d

noncomputable def others {n d : ℕ} (x : Coord n d → ℝ) (i : Coord n d) :=
  Algebra.adjoin ℚ (x '' {i}ᶜ)

def stressed {n : ℕ} (G : Graph n) (d : ℕ) (u v : Fin n) : Prop :=
  ∃ (x : Fin n × Fin d → ℝ) (w : Fin n → Fin n → ℝ),
    AlgebraicIndependent ℚ x ∧ w u v ≠ 0 ∧
    (∀ i j, w i j = w j i) ∧ (∀ i j, ¬ G.Adj i j → w i j = 0) ∧
    ∀ i k, ∑ j, w i j * (x (j,k) - x (i,k)) = 0

noncomputable def low {n : ℕ} (G : Graph n) (d : ℕ) (u : Fin n) : Prop := by
  classical
  exact (univ.filter fun v => stressed G d u v).card = d + 1

def cycleData {n : ℕ} (G : Graph n) (d s : ℕ)
    (f : Fin s × Fin (d-1) → Fin n) : Prop :=
  ∃ (v : Fin s → Fin n) (next : Equiv.Perm (Fin s)),
    3 ≤ s ∧ Function.Injective v ∧
    (∀ i, low G d (v i) ∧ stressed G d (v i) (v (next i)) ∧ next (next i) ≠ i) ∧
    (∀ i, Function.Injective (fun j => f (i,j))) ∧
    (∀ i, ∀ j, f (i,j) ∉ Set.range v ∧ stressed G d (v i) (f (i,j)))

lemma stressed_irrefl {n d : ℕ} (G : Graph n) (u : Fin n) : ¬ stressed G d u u := by
  rintro ⟨_, w, _, hne, _, hadj, _⟩
  exact hne (hadj u u (G.loopless.irrefl u))

lemma stressed_symm {n d : ℕ} (G : Graph n) {u v : Fin n} (h : stressed G d u v) :
    stressed G d v u := by
  rcases h with ⟨x, w, hx, hne, hsym, hadj, heq⟩
  exact ⟨x, w, hx, by rwa [hsym v u], hsym, hadj, heq⟩

def rowVert {n d s : ℕ} (f : Fin s × Fin (d - 1) → Fin n) (i : Fin s) (y : Fin n)
    (r : Fin d) : Fin n :=
  if h : r.1 < d - 1 then f (i, ⟨r.1, h⟩) else y

lemma rowVert_lt {n d s : ℕ} (f : Fin s × Fin (d - 1) → Fin n) (i : Fin s) (y : Fin n)
    {r : Fin d} (h : r.1 < d - 1) :
    rowVert f i y r = f (i, ⟨r.1, h⟩) := by
  simp [rowVert, h]

lemma rowVert_last {n d s : ℕ} (hd : 2 ≤ d) (f : Fin s × Fin (d - 1) → Fin n)
    (i : Fin s) (y : Fin n) :
    rowVert f i y ⟨d - 1, by omega⟩ = y := by
  simp [rowVert]

lemma rowVert_inj {n d s : ℕ} (f : Fin s × Fin (d - 1) → Fin n) (i : Fin s)
    (hfinj : Function.Injective (fun j => f (i, j)))
    {v : Fin s → Fin n} (hfout : ∀ j, f (i, j) ∉ Set.range v)
    {y : Fin n} (hy : y ∈ Set.range v) :
    Function.Injective (rowVert f i y) := by
  intro r₁ r₂ heq
  by_cases h₁ : r₁.1 < d - 1 <;> by_cases h₂ : r₂.1 < d - 1
  · simp only [rowVert, h₁, h₂, ↓reduceDIte] at heq
    exact Fin.ext (congrArg (Fin.val (n := d - 1)) (hfinj heq))
  · simp only [rowVert, h₁, h₂, ↓reduceDIte] at heq
    exact (hfout ⟨r₁.1, h₁⟩ (heq ▸ hy)).elim
  · simp only [rowVert, h₁, h₂, ↓reduceDIte] at heq
    exact (hfout ⟨r₂.1, h₂⟩ (heq.symm ▸ hy)).elim
  · have : r₁.1 = r₂.1 := by omega
    exact Fin.ext this

lemma rowVert_ne_center {n d s : ℕ} (f : Fin s × Fin (d - 1) → Fin n) (i : Fin s)
    {v : Fin s → Fin n} (hfout : ∀ j, f (i, j) ∉ Set.range v)
    {y : Fin n} (hy : y ≠ v i) (r : Fin d) :
    rowVert f i y r ≠ v i := by
  by_cases h : r.1 < d - 1
  · rw [rowVert_lt f i y h]
    intro heq
    exact hfout ⟨r.1, h⟩ ⟨i, heq.symm⟩
  · simp only [rowVert, h, ↓reduceDIte]
    exact hy

def diffMat {R : Type*} [CommRing R] {n d : ℕ} (X : Coord n d → R)
    (u : Fin n) (g : Fin d → Fin n) : Matrix (Fin d) (Fin d) R :=
  fun r k => X (g r, k) - X (u, k)

lemma diffMat_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {n d : ℕ} (X : Coord n d → R) (u : Fin n) (g : Fin d → Fin n) :
    φ.mapMatrix (diffMat X u g) = diffMat (fun p => φ (X p)) u g := by
  ext r k
  simp [diffMat]

lemma diffMat_det_ne_zero {n d : ℕ} {x : Coord n d → ℝ} (hx : AlgebraicIndependent ℚ x)
    (u : Fin n) (g : Fin d → Fin n) (hinj : Function.Injective g) (hne : ∀ r, g r ≠ u) :
    (diffMat x u g).det ≠ 0 := by
  classical
  let φ : MvPolynomial (Coord n d) ℚ →+* ℝ := (MvPolynomial.aeval (R := ℚ) x).toRingHom
  have hpoly : (diffMat x u g).det =
      MvPolynomial.aeval x (diffMat (MvPolynomial.X (R := ℚ)) u g).det := by
    change (diffMat x u g).det = φ (diffMat (MvPolynomial.X (R := ℚ)) u g).det
    rw [RingHom.map_det, diffMat_map]
    simp [φ]
  rw [hpoly]
  intro hzero
  have hpz : (diffMat (MvPolynomial.X (R := ℚ)) u g).det = 0 :=
    hx.eq_zero_of_aeval_eq_zero _ hzero
  let x₀ : Coord n d → ℚ := fun p =>
    if ∃ r : Fin d, g r = p.1 ∧ r = p.2 then 1 else 0
  have hev := congrArg (MvPolynomial.eval x₀) hpz
  rw [map_zero, RingHom.map_det, diffMat_map] at hev
  have hmat : diffMat (fun p => MvPolynomial.eval x₀ (MvPolynomial.X p)) u g =
      (1 : Matrix (Fin d) (Fin d) ℚ) := by
    ext r k
    by_cases hrk : r = k
    · subst hrk
      simp [diffMat, x₀, hne r]
    · have hgk : g k ≠ g r := fun h => hrk (hinj h).symm
      simp [diffMat, x₀, hne k, hrk, hgk]
  rw [hmat, Matrix.det_one] at hev
  exact one_ne_zero hev

lemma cramer_step {n d s : ℕ} {G : Graph n} (hd : 2 ≤ d)
    {f : Fin s × Fin (d - 1) → Fin n} {v : Fin s → Fin n} {next : Equiv.Perm (Fin s)}
    (hv : Function.Injective v)
    (hcyc : ∀ i, low G d (v i) ∧ stressed G d (v i) (v (next i)) ∧ next (next i) ≠ i)
    (hfinj : ∀ i, Function.Injective (fun j => f (i, j)))
    (hfext : ∀ i j, f (i, j) ∉ Set.range v ∧ stressed G d (v i) (f (i, j)))
    {x : Coord n d → ℝ} (hx : AlgebraicIndependent ℚ x)
    {w : Fin n → Fin n → ℝ}
    (hsym : ∀ a b, w a b = w b a)
    (hadj : ∀ a b, ¬ G.Adj a b → w a b = 0)
    (heq : ∀ a k, ∑ b, w a b * (x (b, k) - x (a, k)) = 0)
    (i : Fin s) :
    w (v i) (v (next.symm i)) *
        (diffMat x (v i) (rowVert f i (v (next.symm i)))).det =
      - w (v i) (v (next i)) *
        (diffMat x (v i) (rowVert f i (v (next i)))).det := by
  classical
  let prevV := v (next.symm i)
  let nextV := v (next i)
  have hprev_str : stressed G d (v i) prevV := by
    have h1 := (hcyc (next.symm i)).2.1
    rw [Equiv.apply_symm_apply] at h1
    exact stressed_symm G h1
  have hnext_str : stressed G d (v i) nextV := (hcyc i).2.1
  have hpn_ne : prevV ≠ nextV := by
    intro heqV
    have hidx := hv heqV
    have h2 : i = next (next i) := by
      simpa using congrArg next hidx
    exact (hcyc i).2.2 h2.symm
  have hinj0 : Function.Injective (rowVert f i nextV) :=
    rowVert_inj f i (hfinj i) (fun j => (hfext i j).1) ⟨next i, rfl⟩
  let S₀ : Finset (Fin n) := univ.image (rowVert f i nextV)
  have hprev_not : prevV ∉ S₀ := by
    rw [mem_image]
    rintro ⟨r, _, hr⟩
    by_cases hlt : r.1 < d - 1
    · rw [rowVert_lt f i nextV hlt] at hr
      exact (hfext i ⟨r.1, hlt⟩).1 ⟨next.symm i, hr.symm⟩
    · simp only [rowVert, hlt, ↓reduceDIte] at hr
      exact hpn_ne hr.symm
  let Fset : Finset (Fin n) := univ.filter fun u => stressed G d (v i) u
  have hsub : insert prevV S₀ ⊆ Fset := by
    intro u hu
    rw [mem_filter]
    refine ⟨mem_univ u, ?_⟩
    rcases mem_insert.mp hu with rfl | hu'
    · exact hprev_str
    · rcases mem_image.mp hu' with ⟨r, _, rfl⟩
      by_cases hlt : r.1 < d - 1
      · rw [rowVert_lt f i nextV hlt]
        exact (hfext i ⟨r.1, hlt⟩).2
      · simp only [rowVert, hlt, ↓reduceDIte]
        exact hnext_str
  have hcard_ins : (insert prevV S₀).card = d + 1 := by
    rw [card_insert_of_notMem hprev_not, card_image_of_injective _ hinj0, card_univ, Fintype.card_fin]
  have hcard_F : Fset.card = d + 1 := (hcyc i).1
  have hF_eq : insert prevV S₀ = Fset :=
    eq_of_subset_of_card_le hsub (by omega)
  have hsum_eq : ∀ k : Fin d,
      w (v i) prevV * (x (prevV, k) - x (v i, k)) +
        ∑ r : Fin d, w (v i) (rowVert f i nextV r) *
          (x (rowVert f i nextV r, k) - x (v i, k)) = 0 := by
    intro k
    have h0 := heq (v i) k
    have hrestrict : (∑ b : Fin n, w (v i) b * (x (b, k) - x (v i, k))) =
        ∑ b ∈ Fset, w (v i) b * (x (b, k) - x (v i, k)) := by
      symm
      apply sum_subset (subset_univ _)
      intro b _ hb
      have hnot : ¬ stressed G d (v i) b := by
        simpa [Fset] using hb
      have hw0 : w (v i) b = 0 := by
        by_contra hne
        exact hnot ⟨x, w, hx, hne, hsym, hadj, heq⟩
      simp [hw0]
    rw [hrestrict, ← hF_eq, sum_insert hprev_not, sum_image (fun _ _ _ _ h => hinj0 h)] at h0
    exact h0
  let rLast : Fin d := ⟨d - 1, by omega⟩
  let M₀ := diffMat x (v i) (rowVert f i nextV)
  let M₁ := diffMat x (v i) (rowVert f i prevV)
  have hM₁ : M₁ = M₀.updateRow rLast (fun k => x (prevV, k) - x (v i, k)) := by
    ext r k
    by_cases hr : r = rLast
    · subst hr
      simp [M₁, M₀, rLast, diffMat, rowVert]
    · have hlt : r.1 < d - 1 := by
        have : r.1 ≠ d - 1 := fun h => hr (Fin.ext h)
        omega
      simp [M₁, M₀, hr, diffMat, rowVert, hlt]
  have hvec : w (v i) prevV • (fun k : Fin d => x (prevV, k) - x (v i, k)) =
      ∑ r : Fin d, (- w (v i) (rowVert f i nextV r)) • M₀ r := by
    ext k
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, M₀, diffMat]
    have hk := hsum_eq k
    have hneg : ∑ r : Fin d, -w (v i) (rowVert f i nextV r) *
          (x (rowVert f i nextV r, k) - x (v i, k)) =
        - ∑ r : Fin d, w (v i) (rowVert f i nextV r) *
          (x (rowVert f i nextV r, k) - x (v i, k)) := by
      simp [neg_mul, sum_neg_distrib]
    linarith
  calc
    w (v i) prevV * M₁.det
        = (M₀.updateRow rLast (w (v i) prevV • fun k => x (prevV, k) - x (v i, k))).det := by
          rw [hM₁, Matrix.det_updateRow_smul]
    _ = (M₀.updateRow rLast (∑ r : Fin d, (- w (v i) (rowVert f i nextV r)) • M₀ r)).det := by
          rw [hvec]
    _ = (- w (v i) (rowVert f i nextV rLast)) * M₀.det := by
          rw [Matrix.det_updateRow_sum, smul_eq_mul]
    _ = - w (v i) nextV * M₀.det := by
          rw [rowVert_last hd]

noncomputable def xOther {n d : ℕ} (x : Coord n d → ℝ) (i₀ : Coord n d) (p : Coord n d) :
    others x i₀ := by
  classical
  exact if h : p = i₀ then 0 else ⟨x p, Algebra.subset_adjoin ⟨p, h, rfl⟩⟩

lemma xOther_coe_of_ne {n d : ℕ} (x : Coord n d → ℝ) {i₀ p : Coord n d} (h : p ≠ i₀) :
    (xOther x i₀ p : ℝ) = x p := by
  classical
  simp [xOther, h]

lemma xOther_self {n d : ℕ} (x : Coord n d → ℝ) (i₀ : Coord n d) :
    xOther x i₀ i₀ = 0 := by
  classical
  simp [xOther]

noncomputable def XOther {n d : ℕ} (i₀ : Coord n d) (p : Coord n d) :
    MvPolynomial (Coord n d) ℚ := by
  classical
  exact if p = i₀ then 0 else MvPolynomial.X p

lemma aeval_XOther {n d : ℕ} (x : Coord n d → ℝ) (i₀ p : Coord n d) :
    MvPolynomial.aeval x (XOther i₀ p) = (xOther x i₀ p : ℝ) := by
  classical
  by_cases h : p = i₀
  · subst h
    simp [XOther, xOther]
  · simp [XOther, xOther, h]

lemma eval_XOther_of_zero {n d : ℕ} {x₀ : Coord n d → ℚ} {i₀ : Coord n d} (hz : x₀ i₀ = 0)
    (p : Coord n d) :
    MvPolynomial.eval x₀ (XOther i₀ p) = x₀ p := by
  classical
  by_cases h : p = i₀
  · subst h
    simp [XOther, hz]
  · simp [XOther, h]

theorem main_H3 :
    ∀ (n : ℕ) (G : Graph n) (d s : ℕ) (f : Fin s × Fin (d-1) → Fin n),
      2 ≤ d → cycleData G d s f → ∀ z, (univ.filter fun i => f i = z).card = 1 →
      ∃ (x : Coord n d → ℝ) (j : Fin d), AlgebraicIndependent ℚ x ∧
      ∃ a b c e p q : others x (z,j), a*e ≠ b*c ∧ q ≠ 0 ∧
      ((a:ℝ)*x (z,j) + b) * q = ((c:ℝ)*x (z,j) + e) * p := by
  classical
  intro n G d s f hd hcd z hz
  rcases hcd with ⟨v, next, _, hv, hcyc, hfinj, hfext⟩
  obtain ⟨p₀, hp₀⟩ := Finset.card_eq_one.mp hz
  have hfp₀ : f p₀ = z := by
    have : p₀ ∈ univ.filter fun i => f i = z := by rw [hp₀]; exact mem_singleton_self p₀
    exact (mem_filter.mp this).2
  have huniq : ∀ p, f p = z → p = p₀ := by
    intro p hp
    have : p ∈ univ.filter fun i => f i = z := mem_filter.mpr ⟨mem_univ p, hp⟩
    rw [hp₀] at this
    exact mem_singleton.mp this
  let i₀ : Fin s := p₀.1
  let j₀ : Fin (d - 1) := p₀.2
  have hf_i₀j₀ : f (i₀, j₀) = z := hfp₀
  have hz_not_v : z ∉ Set.range v := hf_i₀j₀ ▸ (hfext i₀ j₀).1
  let L : ℕ := Function.minimalPeriod next i₀
  have hper_mem : i₀ ∈ Function.periodicPts next := next.injective.mem_periodicPts i₀
  have hL_pos : 0 < L := Function.minimalPeriod_pos_of_mem_periodicPts hper_mem
  have hL_eq : next^[L] i₀ = i₀ := Function.isPeriodicPt_minimalPeriod next i₀
  have hnext_ne_self : ∀ i, next i ≠ i := by
    intro i heqi
    have hstr := (hcyc i).2.1
    rw [heqi] at hstr
    exact stressed_irrefl G (v i) hstr
  have hL_ne_one : L ≠ 1 := by
    intro h1
    have : next i₀ = i₀ := by simpa [L, h1] using hL_eq
    exact hnext_ne_self i₀ this
  have hL_ne_two : L ≠ 2 := by
    intro h2
    have : next (next i₀) = i₀ := by simpa [L, h2] using hL_eq
    exact (hcyc i₀).2.2 this
  have hL_ge3 : 3 ≤ L := by omega
  let m : ℕ := L - 1
  have hLm : L = m + 1 := by omega
  let orb : ℕ → Fin s := fun t => next^[t] i₀
  have horb_succ : ∀ t, next (orb t) = orb (t + 1) := fun t =>
    (Function.iterate_succ_apply' next t i₀).symm
  have horb_prev_succ : ∀ t, next.symm (orb (t + 1)) = orb t := by
    intro t
    rw [← horb_succ t, Equiv.symm_apply_apply]
  have horb_zero_eq : orb (m + 1) = orb 0 := by
    simpa [orb, ← hLm] using hL_eq
  have horb_prev_zero : next.symm (orb 0) = orb m := by
    rw [← horb_zero_eq, horb_prev_succ]
  rcases (hcyc i₀).2.1 with ⟨x, w, hx, hw0, hsym, hadj, heq⟩
  let D₁ : Fin s → ℝ := fun i => (diffMat x (v i) (rowVert f i (v (next.symm i)))).det
  let D₀ : Fin s → ℝ := fun i => (diffMat x (v i) (rowVert f i (v (next i)))).det
  have hD₁_nz : ∀ i, D₁ i ≠ 0 := by
    intro i
    apply diffMat_det_ne_zero hx
    · exact rowVert_inj f i (hfinj i) (fun j => (hfext i j).1) ⟨next.symm i, rfl⟩
    · apply rowVert_ne_center f i (fun j => (hfext i j).1)
      intro heqV
      have := hv heqV
      have : i = next i := by simpa using congrArg next this
      exact hnext_ne_self i this.symm
  have hw_all : ∀ t, w (v (orb t)) (v (orb (t + 1))) ≠ 0 := by
    intro t
    induction t with
    | zero =>
        simpa [orb] using hw0
    | succ t ih =>
        have hcr := cramer_step hd hv hcyc hfinj hfext hx hsym hadj heq (orb (t + 1))
        change w (v (orb (t + 1))) (v (next.symm (orb (t + 1)))) * D₁ (orb (t + 1)) =
          - w (v (orb (t + 1))) (v (next (orb (t + 1)))) * D₀ (orb (t + 1)) at hcr
        rw [horb_prev_succ, horb_succ, hsym (v (orb (t + 1))) (v (orb t))] at hcr
        have hlhs : w (v (orb t)) (v (orb (t + 1))) * D₁ (orb (t + 1)) ≠ 0 :=
          mul_ne_zero ih (hD₁_nz (orb (t + 1)))
        rw [hcr] at hlhs
        intro hzero
        apply hlhs
        simp [hzero]
  have hprod_step :
      (∏ t ∈ range (m + 1), w (v (orb t)) (v (next.symm (orb t)))) *
        (∏ t ∈ range (m + 1), D₁ (orb t)) =
      ((-1 : ℝ) ^ (m + 1)) *
        (∏ t ∈ range (m + 1), w (v (orb t)) (v (next (orb t)))) *
        (∏ t ∈ range (m + 1), D₀ (orb t)) := by
    have hneg_pow : (-1 : ℝ) ^ (m + 1) = ∏ _t ∈ range (m + 1), (-1 : ℝ) := by
      rw [prod_const, card_range]
    rw [← prod_mul_distrib, hneg_pow, ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun t _ => ?_
    have hcr := cramer_step hd hv hcyc hfinj hfext hx hsym hadj heq (orb t)
    change w (v (orb t)) (v (next.symm (orb t))) * D₁ (orb t) =
      - w (v (orb t)) (v (next (orb t))) * D₀ (orb t) at hcr
    linarith
  have hw_prod_eq :
      (∏ t ∈ range (m + 1), w (v (orb t)) (v (next.symm (orb t)))) =
      (∏ t ∈ range (m + 1), w (v (orb t)) (v (next (orb t)))) := by
    rw [prod_range_succ', prod_range_succ]
    congr 1
    · refine prod_congr rfl fun t _ => ?_
      rw [horb_prev_succ, horb_succ, hsym]
    · rw [horb_prev_zero, horb_succ, horb_zero_eq, hsym]
  have hw_prod_nz : (∏ t ∈ range (m + 1), w (v (orb t)) (v (next (orb t)))) ≠ 0 := by
    rw [prod_ne_zero_iff]
    intro t _
    rw [horb_succ]
    exact hw_all t
  have hdet_prod :
      (∏ t ∈ range (m + 1), D₁ (orb t)) =
      ((-1 : ℝ) ^ (m + 1)) * (∏ t ∈ range (m + 1), D₀ (orb t)) := by
    apply mul_left_cancel₀ hw_prod_nz
    calc
      (∏ t ∈ range (m + 1), w (v (orb t)) (v (next (orb t)))) *
          (∏ t ∈ range (m + 1), D₁ (orb t))
          = (∏ t ∈ range (m + 1), w (v (orb t)) (v (next.symm (orb t)))) *
              (∏ t ∈ range (m + 1), D₁ (orb t)) := by rw [hw_prod_eq]
      _ = ((-1 : ℝ) ^ (m + 1)) *
            (∏ t ∈ range (m + 1), w (v (orb t)) (v (next (orb t)))) *
            (∏ t ∈ range (m + 1), D₀ (orb t)) := hprod_step
      _ = (∏ t ∈ range (m + 1), w (v (orb t)) (v (next (orb t)))) *
            (((-1 : ℝ) ^ (m + 1)) * (∏ t ∈ range (m + 1), D₀ (orb t))) := by ring
  have hdet_split :
      D₁ i₀ * (∏ t ∈ range m, D₁ (orb (t + 1))) =
      D₀ i₀ * (((-1 : ℝ) ^ (m + 1)) * (∏ t ∈ range m, D₀ (orb (t + 1)))) := by
    have h1 : (∏ t ∈ range (m + 1), D₁ (orb t)) = D₁ i₀ * (∏ t ∈ range m, D₁ (orb (t + 1))) := by
      rw [prod_range_succ', mul_comm]
      rfl
    have h0 : (∏ t ∈ range (m + 1), D₀ (orb t)) = D₀ i₀ * (∏ t ∈ range m, D₀ (orb (t + 1))) := by
      rw [prod_range_succ', mul_comm]
      rfl
    rw [h1, h0] at hdet_prod
    linarith
  let j : Fin d := ⟨j₀.1, by omega⟩
  let rLast : Fin d := ⟨d - 1, by omega⟩
  have hj_ne_last : j ≠ rLast := by
    intro heqj
    have : j₀.1 = d - 1 := congrArg Fin.val heqj
    omega
  let iStar : Coord n d := (z, j)
  let M₁_other : Fin s → Matrix (Fin d) (Fin d) (others x iStar) := fun i =>
    diffMat (xOther x iStar) (v i) (rowVert f i (v (next.symm i)))
  let M₀_other : Fin s → Matrix (Fin d) (Fin d) (others x iStar) := fun i =>
    diffMat (xOther x iStar) (v i) (rowVert f i (v (next i)))
  have horb_ne_i₀ : ∀ t ∈ range m, orb (t + 1) ≠ i₀ := by
    intro t ht heq_orb
    have hlt1 : t + 1 < L := by
      have := mem_range.mp ht
      omega
    have hlt0 : 0 < L := hL_pos
    have := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hlt1 hlt0).mp heq_orb
    omega
  have hrow_ne_z : ∀ i, i ≠ i₀ → ∀ y ∈ Set.range v, ∀ r : Fin d, rowVert f i y r ≠ z := by
    intro i hi y hy r hrz
    by_cases hlt : r.1 < d - 1
    · rw [rowVert_lt f i y hlt] at hrz
      have hp := huniq (i, ⟨r.1, hlt⟩) hrz
      exact hi (congrArg Prod.fst hp)
    · simp only [rowVert, hlt, ↓reduceDIte] at hrz
      exact hz_not_v (hrz ▸ hy)
  have hM₁_coe : ∀ t ∈ range m, ((M₁_other (orb (t + 1))).det : ℝ) = D₁ (orb (t + 1)) := by
    intro t ht
    have hi := horb_ne_i₀ t ht
    change (others x iStar).val.toRingHom (M₁_other (orb (t + 1))).det = D₁ (orb (t + 1))
    rw [RingHom.map_det]
    congr 1
    ext r k
    have h1 : (rowVert f (orb (t + 1)) (v (next.symm (orb (t + 1)))) r, k) ≠ iStar := by
      intro heqp
      exact hrow_ne_z _ hi _ ⟨_, rfl⟩ r (congrArg Prod.fst heqp)
    have h2 : (v (orb (t + 1)), k) ≠ iStar := by
      intro heqp
      exact hz_not_v ⟨_, congrArg Prod.fst heqp⟩
    simp [M₁_other, diffMat, xOther_coe_of_ne x h1, xOther_coe_of_ne x h2]
  have hM₀_coe : ∀ t ∈ range m, ((M₀_other (orb (t + 1))).det : ℝ) = D₀ (orb (t + 1)) := by
    intro t ht
    have hi := horb_ne_i₀ t ht
    change (others x iStar).val.toRingHom (M₀_other (orb (t + 1))).det = D₀ (orb (t + 1))
    rw [RingHom.map_det]
    congr 1
    ext r k
    have h1 : (rowVert f (orb (t + 1)) (v (next (orb (t + 1)))) r, k) ≠ iStar := by
      intro heqp
      exact hrow_ne_z _ hi _ ⟨_, rfl⟩ r (congrArg Prod.fst heqp)
    have h2 : (v (orb (t + 1)), k) ≠ iStar := by
      intro heqp
      exact hz_not_v ⟨_, congrArg Prod.fst heqp⟩
    simp [M₀_other, diffMat, xOther_coe_of_ne x h1, xOther_coe_of_ne x h2]
  let q : others x iStar := ∏ t ∈ range m, (M₁_other (orb (t + 1))).det
  let p : others x iStar := (-1) ^ (m + 1) * ∏ t ∈ range m, (M₀_other (orb (t + 1))).det
  have hq_coe : (q : ℝ) = ∏ t ∈ range m, D₁ (orb (t + 1)) := by
    simp [q]
    exact prod_congr rfl hM₁_coe
  have hp_coe : (p : ℝ) = ((-1 : ℝ) ^ (m + 1)) * ∏ t ∈ range m, D₀ (orb (t + 1)) := by
    have hM₀_prod :
        (((∏ t ∈ range m, (M₀_other (orb (t + 1))).det : others x iStar)) : ℝ) =
        ∏ t ∈ range m, D₀ (orb (t + 1)) := by
      simp
      exact prod_congr rfl hM₀_coe
    change (((-1 : others x iStar) ^ (m + 1) *
        ∏ t ∈ range m, (M₀_other (orb (t + 1))).det : others x iStar) : ℝ) = _
    rw [MulMemClass.coe_mul, hM₀_prod]
    simp
  have hq_nz : q ≠ 0 := by
    intro hqz
    have hq_real : (q : ℝ) = 0 := by simp [hqz]
    rw [hq_coe] at hq_real
    have : (∏ t ∈ range m, D₁ (orb (t + 1))) ≠ 0 :=
      prod_ne_zero_iff.mpr fun t _ => hD₁_nz (orb (t + 1))
    exact this hq_real
  let vSlope : Fin d → others x iStar := fun k => if k = j then 1 else 0
  let y₁ : Fin n := v (next.symm i₀)
  let y₀ : Fin n := v (next i₀)
  let bMat : Matrix (Fin d) (Fin d) (others x iStar) := diffMat (xOther x iStar) (v i₀) (rowVert f i₀ y₁)
  let aMat : Matrix (Fin d) (Fin d) (others x iStar) := bMat.updateRow j vSlope
  let eMat : Matrix (Fin d) (Fin d) (others x iStar) := diffMat (xOther x iStar) (v i₀) (rowVert f i₀ y₀)
  let cMat : Matrix (Fin d) (Fin d) (others x iStar) := eMat.updateRow j vSlope
  let a : others x iStar := aMat.det
  let b : others x iStar := bMat.det
  let c : others x iStar := cMat.det
  let e : others x iStar := eMat.det
  have hrow_i₀_z : ∀ y ∈ Set.range v, ∀ r : Fin d, rowVert f i₀ y r = z ↔ r = j := by
    intro y hy r
    constructor
    · intro hrz
      by_cases hlt : r.1 < d - 1
      · rw [rowVert_lt f i₀ y hlt] at hrz
        have hpair := huniq (i₀, ⟨r.1, hlt⟩) hrz
        have hval : r.1 = j₀.1 := congrArg (fun q => q.2.1) hpair
        exact Fin.ext hval
      · simp only [rowVert, hlt, ↓reduceDIte] at hrz
        exact (hz_not_v (hrz ▸ hy)).elim
    · rintro rfl
      have hlt : j.1 < d - 1 := j₀.2
      rw [rowVert_lt f i₀ y hlt]
      exact hf_i₀j₀
  have hsplit_det : ∀ y ∈ Set.range v,
      (diffMat x (v i₀) (rowVert f i₀ y)).det =
        (((diffMat (xOther x iStar) (v i₀) (rowVert f i₀ y)).updateRow j vSlope).det : ℝ) *
          x (z, j) +
        ((diffMat (xOther x iStar) (v i₀) (rowVert f i₀ y)).det : ℝ) := by
    intro y hy
    let M_oth := diffMat (xOther x iStar) (v i₀) (rowVert f i₀ y)
    let M_real := (others x iStar).val.toRingHom.mapMatrix M_oth
    let vSlope_real : Fin d → ℝ := fun k => if k = j then 1 else 0
    have hM_eq : diffMat x (v i₀) (rowVert f i₀ y) =
        M_real.updateRow j (x (z, j) • vSlope_real + M_real j) := by
      ext r k
      have hu_ne : (v i₀, k) ≠ iStar := fun h => hz_not_v ⟨i₀, congrArg Prod.fst h⟩
      by_cases hr : r = j
      · subst hr
        have hrz : rowVert f i₀ y j = z := (hrow_i₀_z y hy j).mpr rfl
        by_cases hk : k = j
        · subst hk
          have hself : (xOther x iStar (z, j) : ℝ) = 0 := by
            change (xOther x iStar iStar : ℝ) = 0
            simp [xOther_self]
          simp [vSlope_real, M_real, M_oth, diffMat, hrz, xOther_coe_of_ne x hu_ne, hself]
          ring
        · have hne : (z, k) ≠ iStar := fun h => hk (congrArg Prod.snd h)
          simp [vSlope_real, M_real, M_oth, diffMat, hrz, hk,
            xOther_coe_of_ne x hne, xOther_coe_of_ne x hu_ne]
      · have hne_z : rowVert f i₀ y r ≠ z := fun h => hr ((hrow_i₀_z y hy r).mp h)
        have hne_p : (rowVert f i₀ y r, k) ≠ iStar := fun h => hne_z (congrArg Prod.fst h)
        simp [hr, M_real, M_oth, diffMat, xOther_coe_of_ne x hne_p, xOther_coe_of_ne x hu_ne]
    rw [hM_eq, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
    have ha_map : (M_real.updateRow j vSlope_real).det =
        (((M_oth.updateRow j vSlope).det : others x iStar) : ℝ) := by
      change _ = (others x iStar).val.toRingHom (M_oth.updateRow j vSlope).det
      rw [RingHom.map_det]
      congr 1
      ext r k
      by_cases hr : r = j
      · subst hr
        by_cases hk : k = j <;> simp [vSlope_real, vSlope, hk]
      · simp [hr, M_real]
    have hb_map : M_real.det = ((M_oth.det : others x iStar) : ℝ) := by
      change _ = (others x iStar).val.toRingHom M_oth.det
      rw [RingHom.map_det]
    rw [ha_map, hb_map]
    ring
  have hD₁_i₀ : D₁ i₀ = (a : ℝ) * x (z, j) + (b : ℝ) :=
    hsplit_det y₁ ⟨next.symm i₀, rfl⟩
  have hD₀_i₀ : D₀ i₀ = (c : ℝ) * x (z, j) + (e : ℝ) :=
    hsplit_det y₀ ⟨next i₀, rfl⟩
  have hrel : ((a : ℝ) * x (z, j) + (b : ℝ)) * (q : ℝ) =
      ((c : ℝ) * x (z, j) + (e : ℝ)) * (p : ℝ) := by
    rw [← hD₁_i₀, ← hD₀_i₀, hq_coe, hp_coe]
    exact hdet_split
  have hdet_ne : a * e ≠ b * c := by
    intro hae_eq
    have hae_real : (a : ℝ) * (e : ℝ) - (b : ℝ) * (c : ℝ) = 0 := by
      have := congrArg Subtype.val hae_eq
      change (a : ℝ) * (e : ℝ) = (b : ℝ) * (c : ℝ) at this
      linarith
    let vSlopeP : Fin d → MvPolynomial (Coord n d) ℚ := fun k => if k = j then 1 else 0
    let bMatP := diffMat (XOther iStar) (v i₀) (rowVert f i₀ y₁)
    let aMatP := bMatP.updateRow j vSlopeP
    let eMatP := diffMat (XOther iStar) (v i₀) (rowVert f i₀ y₀)
    let cMatP := eMatP.updateRow j vSlopeP
    let poly := aMatP.det * eMatP.det - bMatP.det * cMatP.det
    let φ : MvPolynomial (Coord n d) ℚ →+* ℝ := (MvPolynomial.aeval (R := ℚ) x).toRingHom
    have haeval_b : MvPolynomial.aeval x bMatP.det = (b : ℝ) := by
      change φ bMatP.det = (others x iStar).val.toRingHom bMat.det
      rw [RingHom.map_det, RingHom.map_det]
      congr 1
      ext r k
      simp [φ, bMatP, bMat, diffMat, aeval_XOther, AlgHom.toRingHom_eq_coe]
    have haeval_e : MvPolynomial.aeval x eMatP.det = (e : ℝ) := by
      change φ eMatP.det = (others x iStar).val.toRingHom eMat.det
      rw [RingHom.map_det, RingHom.map_det]
      congr 1
      ext r k
      simp [φ, eMatP, eMat, diffMat, aeval_XOther, AlgHom.toRingHom_eq_coe]
    have haeval_a : MvPolynomial.aeval x aMatP.det = (a : ℝ) := by
      change φ aMatP.det = (others x iStar).val.toRingHom aMat.det
      rw [RingHom.map_det, RingHom.map_det]
      congr 1
      ext r k
      by_cases hr : r = j
      · subst hr
        by_cases hk : k = j <;> simp [φ, aMatP, aMat, vSlopeP, vSlope, hk, AlgHom.toRingHom_eq_coe]
      · simp [φ, aMatP, aMat, hr, bMatP, bMat, diffMat, aeval_XOther, AlgHom.toRingHom_eq_coe]
    have haeval_c : MvPolynomial.aeval x cMatP.det = (c : ℝ) := by
      change φ cMatP.det = (others x iStar).val.toRingHom cMat.det
      rw [RingHom.map_det, RingHom.map_det]
      congr 1
      ext r k
      by_cases hr : r = j
      · subst hr
        by_cases hk : k = j <;> simp [φ, cMatP, cMat, vSlopeP, vSlope, hk, AlgHom.toRingHom_eq_coe]
      · simp [φ, cMatP, cMat, hr, eMatP, eMat, diffMat, aeval_XOther, AlgHom.toRingHom_eq_coe]
    have hpoly_aeval : MvPolynomial.aeval x poly = 0 := by
      simp only [poly, map_sub, map_mul, haeval_a, haeval_e, haeval_b, haeval_c, hae_real]
    have hpoly_zero : poly = 0 := hx.eq_zero_of_aeval_eq_zero poly hpoly_aeval
    have hy₁_ne_y₀ : y₁ ≠ y₀ := by
      intro heqy
      have hidx := hv heqy
      have : i₀ = next (next i₀) := by simpa using congrArg next hidx
      exact (hcyc i₀).2.2 this.symm
    have hy₁_ne_u : y₁ ≠ v i₀ := by
      intro heqy
      have hidx := hv heqy
      have : i₀ = next i₀ := by simpa using congrArg next hidx
      exact hnext_ne_self i₀ this.symm
    have hy₀_ne_u : y₀ ≠ v i₀ := by
      intro heqy
      exact hnext_ne_self i₀ (hv heqy)
    let x₀ : Coord n d → ℚ := fun q =>
      if q.1 = z ∨ q.1 = y₁ then (if q.2 = rLast then 1 else 0)
      else if q.1 = y₀ then (if q.2 = j then 1 else 0)
      else if ∃ r : Fin (d - 1), r ≠ j₀ ∧ f (i₀, r) = q.1 ∧ r.1 = q.2.1 then 1
      else 0
    have hx₀_star : x₀ iStar = 0 := by
      simp [x₀, iStar, hj_ne_last]
    have hx₀_u : ∀ k, x₀ (v i₀, k) = 0 := by
      intro k
      have h1 : v i₀ ≠ z := fun h => hz_not_v ⟨i₀, h⟩
      have h2 : v i₀ ≠ y₁ := hy₁_ne_u.symm
      have h3 : v i₀ ≠ y₀ := hy₀_ne_u.symm
      have h4 : ¬ ∃ r : Fin (d - 1), r ≠ j₀ ∧ f (i₀, r) = v i₀ ∧ r.1 = k.1 := by
        rintro ⟨r, _, hfr, _⟩
        exact (hfext i₀ r).1 ⟨i₀, hfr.symm⟩
      simp [x₀, h1, h2, h3, h4]
    have hx₀_z : ∀ k, x₀ (z, k) = if k = rLast then 1 else 0 := by
      intro k
      simp [x₀]
    have hx₀_y₁ : ∀ k, x₀ (y₁, k) = if k = rLast then 1 else 0 := by
      intro k
      simp [x₀]
    have hx₀_y₀ : ∀ k, x₀ (y₀, k) = if k = j then 1 else 0 := by
      intro k
      have h1 : y₀ ≠ z := fun h => hz_not_v ⟨next i₀, h⟩
      simp [x₀, h1, hy₁_ne_y₀.symm]
    have hx₀_f : ∀ (r : Fin (d - 1)), r ≠ j₀ → ∀ k : Fin d,
        x₀ (f (i₀, r), k) = if r.1 = k.1 then 1 else 0 := by
      intro r hrj k
      have h1 : f (i₀, r) ≠ z := fun h => hrj (hfinj i₀ (h.trans hf_i₀j₀.symm))
      have h2 : f (i₀, r) ≠ y₁ := fun h => (hfext i₀ r).1 ⟨next.symm i₀, h.symm⟩
      have h3 : f (i₀, r) ≠ y₀ := fun h => (hfext i₀ r).1 ⟨next i₀, h.symm⟩
      have h4 : (∃ r' : Fin (d - 1), r' ≠ j₀ ∧ f (i₀, r') = f (i₀, r) ∧ r'.1 = k.1) ↔ r.1 = k.1 := by
        constructor
        · rintro ⟨r', _, hfr, hk⟩
          rw [← hfinj i₀ hfr]
          exact hk
        · intro hk
          exact ⟨r, hrj, rfl, hk⟩
      simp [x₀, h1, h2, h3, h4]
    have hb_ev : MvPolynomial.eval x₀ bMatP.det = 0 := by
      rw [RingHom.map_det]
      apply Matrix.det_zero_of_row_eq hj_ne_last
      ext k
      have hrj : rowVert f i₀ y₁ j = z := (hrow_i₀_z y₁ ⟨_, rfl⟩ j).mpr rfl
      have hrl : rowVert f i₀ y₁ rLast = y₁ := rowVert_last hd f i₀ y₁
      simp [bMatP, diffMat, eval_XOther_of_zero hx₀_star, hrj, hrl, hx₀_z, hx₀_y₁, hx₀_u]
    have ha_ev : MvPolynomial.eval x₀ aMatP.det = 1 := by
      rw [RingHom.map_det]
      have hid : (MvPolynomial.eval x₀).mapMatrix aMatP = (1 : Matrix (Fin d) (Fin d) ℚ) := by
        ext r k
        by_cases hr : r = j
        · subst hr
          by_cases hk : k = j
          · subst hk
            simp [aMatP, vSlopeP]
          · simp [aMatP, vSlopeP, hk, Ne.symm hk]
        · by_cases hlt : r.1 < d - 1
          · let r' : Fin (d - 1) := ⟨r.1, hlt⟩
            have hr' : r' ≠ j₀ := by
              intro h
              apply hr
              apply Fin.ext
              change r'.1 = j₀.1
              exact congrArg Fin.val h
            have hrv : rowVert f i₀ y₁ r = f (i₀, r') := rowVert_lt f i₀ y₁ hlt
            have hrk : (r'.1 = k.1) ↔ (r = k) := by
              change (r.1 = k.1) ↔ (r = k)
              exact ⟨Fin.ext, congrArg Fin.val⟩
            simp [aMatP, hr, bMatP, diffMat, eval_XOther_of_zero hx₀_star, hrv,
              hx₀_f r' hr', hx₀_u, Matrix.one_apply, hrk]
          · have hrl : r = rLast := by
              apply Fin.ext
              have hr2 : r.1 < d := r.2
              change r.1 = d - 1
              omega
            subst hrl
            have hrv : rowVert f i₀ y₁ rLast = y₁ := rowVert_last hd f i₀ y₁
            have hkl : (k = rLast) ↔ (rLast = k) := eq_comm
            simp [aMatP, hr, bMatP, diffMat, eval_XOther_of_zero hx₀_star, hrv,
              hx₀_y₁, hx₀_u, Matrix.one_apply, hkl]
      rw [hid, Matrix.det_one]
    have he_ev : MvPolynomial.eval x₀ eMatP.det ≠ 0 := by
      rw [RingHom.map_det]
      let E₀ := (MvPolynomial.eval x₀).mapMatrix eMatP
      let σ := Equiv.swap j rLast
      have hE₀ : ∀ r k, E₀ r k = if σ r = k then 1 else 0 := by
        intro r k
        by_cases hrj : r = j
        · subst hrj
          have hrv : rowVert f i₀ y₀ j = z := (hrow_i₀_z y₀ ⟨_, rfl⟩ j).mpr rfl
          have hkl : (k = rLast) ↔ (rLast = k) := eq_comm
          simp [E₀, eMatP, diffMat, eval_XOther_of_zero hx₀_star, hrv, hx₀_z, hx₀_u, σ, hkl]
        · by_cases hrl : r = rLast
          · subst hrl
            have hrv : rowVert f i₀ y₀ rLast = y₀ := rowVert_last hd f i₀ y₀
            have hkj : (k = j) ↔ (j = k) := eq_comm
            simp [E₀, eMatP, diffMat, eval_XOther_of_zero hx₀_star, hrv, hx₀_y₀, hx₀_u,
              σ, Equiv.swap_apply_right, hkj]
          · have hlt : r.1 < d - 1 := by
              have : r.1 ≠ d - 1 := fun h => hrl (Fin.ext h)
              omega
            let r' : Fin (d - 1) := ⟨r.1, hlt⟩
            have hr' : r' ≠ j₀ := by
              intro h
              apply hrj
              apply Fin.ext
              change r'.1 = j₀.1
              exact congrArg Fin.val h
            have hrv : rowVert f i₀ y₀ r = f (i₀, r') := rowVert_lt f i₀ y₀ hlt
            have hsw : σ r = r := Equiv.swap_apply_of_ne_of_ne hrj hrl
            have hrk : (r'.1 = k.1) ↔ (r = k) := by
              change (r.1 = k.1) ↔ (r = k)
              exact ⟨Fin.ext, congrArg Fin.val⟩
            simp [E₀, eMatP, diffMat, eval_XOther_of_zero hx₀_star, hrv,
              hx₀_f r' hr', hx₀_u, hsw, hrk]
      have hsq : E₀ * E₀ = 1 := by
        ext r k
        simp only [Matrix.mul_apply, hE₀, Matrix.one_apply]
        rw [Finset.sum_eq_single (σ r)]
        · simp [σ]
        · intro b _ hb
          have : σ r ≠ b := hb.symm
          simp [this]
        · intro hnot
          exact (hnot (mem_univ _)).elim
      have hdet_sq : E₀.det * E₀.det = 1 := by
        rw [← Matrix.det_mul, hsq, Matrix.det_one]
      intro hzE
      rw [hzE, zero_mul] at hdet_sq
      exact zero_ne_one hdet_sq
    have hev_poly := congrArg (MvPolynomial.eval x₀) hpoly_zero
    simp only [poly, map_sub, map_mul, map_zero, ha_ev, hb_ev, one_mul, zero_mul, sub_zero] at hev_poly
    exact he_ev hev_poly
  exact ⟨x, j, hx, a, b, c, e, p, q, hdet_ne, hq_nz, hrel⟩

end OMA.P_arxiv_2108_02185_R1_H3_R1_H3

theorem OMA.solution : OMA.R_arxiv_2108_02185_R1_H3_R1.H3 :=
  OMA.P_arxiv_2108_02185_R1_H3_R1_H3.main_H3
