import OMAReductions.R_mo_169046_R1
import Mathlib

-- Step mo-169046.R1.H1: hypothesis H1 of reduction mo-169046.R1
-- Credit: @MatEE404
-- H1 := let m (d : ℕ) : Matrix (Nat.Partition d) (Nat.Partition d) ℚ :=     (Matrix.of fun (ρ κ : Nat.Partition d) => (psumPart (Fin d) ℚ ρ).coeff       (Finsupp.equivFunOnFinite.symm fun i : Fin d =>         ((κ.parts.sort (· ≥ ·))[i.val]?).getD 0))⁻¹   ∀ d, IsUnit (m d) ∧ ∀ N, d ≤ N → ∀ lam : Nat.Partition d,     msymm (Fin N) ℝ lam = ∑ ρ, (m d lam ρ : ℝ) • psumPart (Fin N) ℝ ρ

namespace PsumM

open MvPolynomial

/-- multiset of nonzero exponents -/
def typ {N : ℕ} (e : Fin N →₀ ℕ) : Multiset ℕ :=
  (Finset.univ.val.map (fun i => e i)).filter (· ≠ 0)

def F : List ℕ → Multiset ℕ → ℕ
  | [], T => if T = 0 then 1 else 0
  | r :: l, T => (T.map (fun v => if r ≤ v then
      F l (if v = r then T.erase v else (v - r) ::ₘ T.erase v) else 0)).sum

theorem typ_eq_zero {N : ℕ} (e : Fin N →₀ ℕ) : typ e = 0 ↔ e = 0 := by
  simp [typ, Finsupp.ext_iff]

theorem typ_sub {N : ℕ} (e : Fin N →₀ ℕ) (i : Fin N) (r : ℕ) (hr : 0 < r) (hle : r ≤ e i) :
    typ (e - Finsupp.single i r) =
      (if e i = r then (typ e).erase (e i) else (e i - r) ::ₘ (typ e).erase (e i)) := by
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem (Finset.mem_univ_val i)
  have hn : i ∉ s := (Multiset.nodup_cons.1 (hs ▸ Finset.univ.nodup)).1
  have h : s.map (fun j => (e - Finsupp.single i r) j) = s.map (fun j => e j) :=
    Multiset.map_congr rfl fun j hj => by
      simp [Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem hj hn)]
  have h0 : e i ≠ 0 := by omega
  simp only [typ, hs, Multiset.map_cons, h]
  rw [Multiset.filter_cons_of_pos (p := (· ≠ 0)) _ h0, Multiset.erase_cons_head,
    Finsupp.tsub_apply, Finsupp.single_eq_same]
  split_ifs with hc
  · simp [hc]
  · exact Multiset.filter_cons_of_pos _ (by omega)

theorem sum_typ {N : ℕ} (e : Fin N →₀ ℕ) (g : ℕ → ℕ) (hg : g 0 = 0) :
    ((typ e).map g).sum = ∑ i, g (e i) := by
  rw [typ, Multiset.filter_map, Multiset.map_map]
  exact Finset.sum_filter_of_ne (s := Finset.univ) (p := fun i => e i ≠ 0) fun i _ h h0 => h (h0 ▸ hg)

theorem coeff_prod_psum {R : Type*} [CommRing R] {N : ℕ} (l : List ℕ) (hl : ∀ r ∈ l, 0 < r)
    (e : Fin N →₀ ℕ) :
    ((l.map (psum (Fin N) R)).prod).coeff e = (F l (typ e) : R) := by
  induction l generalizing e with
  | nil => simp [coeff_one, F, typ_eq_zero]; simp [eq_comm]
  | cons r l ih =>
    obtain ⟨hr, hl⟩ := List.forall_mem_cons.1 hl
    simp only [List.map_cons, List.prod_cons, psum, Finset.sum_mul, coeff_sum, F]
    rw [sum_typ, Nat.cast_sum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [X_pow_eq_monomial, coeff_monomial_mul', one_mul]
      simp only [Finsupp.single_le_iff]
      by_cases h : r ≤ e i <;> simp [h, ih hl, typ_sub e i r hr]
    · simp [hr.ne']

theorem F_ne_zero (l : List ℕ) : ∀ {T : Multiset ℕ}, F l T ≠ 0 →
    Multiset.card T ≤ l.length ∧ T.sum = l.sum ∧
      (Multiset.card T = l.length → T = (l : Multiset ℕ)) := by
  induction l with
  | nil =>
    intro T h
    simp [F] at h
    simp [h]
  | cons r l ih =>
    intro T h
    rw [F] at h
    have := mt Multiset.sum_eq_zero h
    simp at this
    obtain ⟨v, hv, hrv, hne⟩ := this
    obtain ⟨U, rfl⟩ := Multiset.exists_cons_of_mem hv
    rw [Multiset.erase_cons_head] at hne
    split_ifs at hne with hvr <;> obtain ⟨h1, h2, h3⟩ := ih hne
    · subst hvr
      exact ⟨by simpa, by simpa, fun hc => by rw [h3 (by simpa using hc)]; rfl⟩
    · simp at h1 h2
      refine ⟨by simp; omega, by simp; omega, fun hc => ?_⟩
      simp at hc; omega

theorem F_self (l : List ℕ) : 0 < F l (l : Multiset ℕ) := by
  induction l with
  | nil => simp [F]
  | cons r l ih =>
    rw [F, ← Multiset.cons_coe, Multiset.map_cons, Multiset.sum_cons]
    simp [ih]

theorem prod_map_X {R : Type*} [CommRing R] {σ : Type*} [DecidableEq σ] (s : Multiset σ) :
    (s.map (X : σ → MvPolynomial σ R)).prod = monomial (Multiset.toFinsupp s) 1 := by
  rw [Finset.prod_multiset_map_count, ← prod_X_pow_eq_monomial, Multiset.toFinsupp_support]
  simp

theorem typ_toFinsupp {N : ℕ} (s : Multiset (Fin N)) :
    typ (Multiset.toFinsupp s) = s.dedup.map (fun a => s.count a) := by
  simp only [typ, Multiset.toFinsupp_apply, Multiset.filter_map, ← Finset.filter_val,
    ← Multiset.toFinset_val]
  congr 2
  ext
  simp

theorem coeff_msymm {R : Type*} [CommRing R] {N n : ℕ} (μ : n.Partition) (e : Fin N →₀ ℕ) :
    (msymm (Fin N) R μ).coeff e = if typ e = μ.parts then 1 else 0 := by
  classical
  rw [msymm, coeff_sum]
  simp only [prod_map_X, coeff_monomial]
  split_ifs with h
  · have hcard : Multiset.card (Finsupp.toMultiset e) = n := by
      rw [Finsupp.card_toMultiset, Finsupp.sum_fintype _ _ fun _ => rfl, ← sum_typ e id rfl,
        Multiset.map_id, h, μ.parts_sum]
    have hs0 : Nat.Partition.ofSym ⟨_, hcard⟩ = μ := Nat.Partition.ext <| by
      change (Finsupp.toMultiset e).dedup.map (fun a => (Finsupp.toMultiset e).count a) = μ.parts
      rw [← typ_toFinsupp, Finsupp.toMultiset_toFinsupp, h]
    rw [Fintype.sum_eq_single ⟨_, hs0⟩ fun s hs => if_neg fun heq => hs <| Subtype.ext <|
      Sym.coe_injective <| by
        change s.1.1 = Finsupp.toMultiset e
        rw [← heq, Multiset.toFinsupp_toMultiset]]
    simp
  · refine Finset.sum_eq_zero fun s _ => if_neg fun heq => h ?_
    rw [← heq, typ_toFinsupp]
    exact congrArg Nat.Partition.parts s.2

noncomputable def sample (d : ℕ) (κ : Nat.Partition d) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i : Fin d => ((κ.parts.sort (· ≥ ·))[i.val]?).getD 0

noncomputable def Amat (d : ℕ) : Matrix (Nat.Partition d) (Nat.Partition d) ℚ :=
  Matrix.of fun (ρ κ : Nat.Partition d) => (psumPart (Fin d) ℚ ρ).coeff (sample d κ)

theorem typ_sample {d : ℕ} (κ : Nat.Partition d) : typ (sample d κ) = κ.parts := by
  have hle := Multiset.card_nsmul_le_sum (s := κ.parts) (a := 1) fun x hx => κ.parts_pos hx
  set L := κ.parts.sort (· ≥ ·) with hL
  rw [κ.parts_sum, ← κ.parts.length_sort (· ≥ ·), ← hL, smul_eq_mul, mul_one] at hle
  have hof : List.ofFn (fun i : Fin d => (L[i.val]?).getD 0) =
      L ++ List.replicate (d - L.length) 0 := by
    apply List.ext_getElem
    · simp; omega
    · intros; grind
  have h1 : L.filter (· ≠ 0) = L := List.filter_eq_self.2 fun a ha => by
    simpa using (κ.parts_pos ((Multiset.mem_sort _).1 ha)).ne'
  change (Finset.univ.val.map fun i : Fin d => (L[i.val]?).getD 0).filter (· ≠ 0) = _
  rw [Fin.univ_val_map, hof, Multiset.filter_coe, List.filter_append, h1]
  simp [hL]

theorem coeff_psumPart {R : Type*} [CommRing R] {N d : ℕ} (ρ : Nat.Partition d) (e : Fin N →₀ ℕ) :
    (psumPart (Fin N) R ρ).coeff e = (F ρ.parts.toList (typ e) : R) := by
  rw [psumPart, ← Multiset.prod_map_toList]
  exact coeff_prod_psum _ (fun r hr => ρ.parts_pos (Multiset.mem_toList.1 hr)) e

theorem Amat_eq {d : ℕ} (ρ κ : Nat.Partition d) : Amat d ρ κ = (F ρ.parts.toList κ.parts : ℚ) := by
  simp only [Amat, Matrix.of_apply, coeff_psumPart, typ_sample]

theorem Amat_isUnit (d : ℕ) : IsUnit (Amat d) := by
  have key : ∀ ρ κ : Nat.Partition d, Amat d ρ κ ≠ 0 →
      Multiset.card κ.parts < Multiset.card ρ.parts ∨ κ = ρ := by
    intro ρ κ h
    rw [Amat_eq, Nat.cast_ne_zero] at h
    obtain ⟨h1, -, h3⟩ := F_ne_zero _ h
    rw [Multiset.length_toList] at h1 h3
    refine h1.lt_or_eq.imp_right fun h => Nat.Partition.ext ?_
    rw [h3 h, Multiset.coe_toList]
  have hB : (Amat d).transpose.BlockTriangular fun ρ => Multiset.card ρ.parts := by
    intro i j hij
    by_contra h
    rcases key j i h with h | rfl
    exacts [hij.asymm h, hij.false]
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ← Matrix.det_transpose, hB.det,
    Finset.prod_ne_zero_iff]
  intro a _
  have : (Amat d).transpose.toSquareBlock (fun ρ => Multiset.card ρ.parts) a =
      Matrix.diagonal fun i => Amat d i.1 i.1 := by
    ext i j
    rcases eq_or_ne i j with rfl | hne
    · exact (Matrix.diagonal_apply_eq _ _).symm
    · rw [Matrix.diagonal_apply_ne _ hne]
      by_contra h
      rcases key j.1 i.1 h with h | h
      · exact absurd h (i.2.trans j.2.symm).not_lt
      · exact hne (Subtype.ext h)
  rw [this, Matrix.det_diagonal, Finset.prod_ne_zero_iff]
  intro i _
  rw [Amat_eq, Nat.cast_ne_zero]
  simpa using (F_self i.1.parts.toList).ne'

theorem psum_expand {N d : ℕ} (ρ : Nat.Partition d) :
    psumPart (Fin N) ℝ ρ = ∑ κ : Nat.Partition d, ((Amat d ρ κ : ℚ) : ℝ) • msymm (Fin N) ℝ κ := by
  ext e
  simp only [coeff_psumPart, coeff_sum, coeff_smul, coeff_msymm, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Amat_eq, Rat.cast_natCast]
  by_cases h : ∃ κ : Nat.Partition d, typ e = κ.parts
  · obtain ⟨κ, hκ⟩ := h
    simp [hκ, ← Nat.Partition.ext_iff]
  · rw [Finset.sum_eq_zero fun κ _ => if_neg fun h' => h ⟨κ, h'⟩]
    by_contra hF
    obtain ⟨-, h2, -⟩ := F_ne_zero _ (Nat.cast_ne_zero.1 hF)
    refine h ⟨⟨typ e, fun hi => Nat.pos_of_ne_zero (Multiset.mem_filter.1 hi).2, ?_⟩, rfl⟩
    rw [h2, Multiset.sum_toList, ρ.parts_sum]

end PsumM

theorem OMA.solution : OMA.R_mo_169046_R1.H1 := by
  unfold OMA.R_mo_169046_R1.H1
  intro m d
  have h := PsumM.Amat_isUnit d
  refine ⟨Matrix.isUnit_nonsing_inv_iff.2 h, fun N _ lam => ?_⟩
  have hinv : m d * PsumM.Amat d = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 h)
  simp_rw [PsumM.psum_expand (N := N), Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, ← Rat.cast_mul, ← Rat.cast_sum, ← Matrix.mul_apply, hinv]
  simp [Matrix.one_apply, apply_ite, ite_smul]
