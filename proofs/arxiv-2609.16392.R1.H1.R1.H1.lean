import OMAReductions.R_arxiv_2609_16392_R1_H1_R1
import Mathlib

-- Credit: @Qwert-ly

section
open Classical
open Filter Topology NumberField UniqueFactorizationMonoid IsDedekindDomain
open OMA.S_arxiv_2609_16392
open scoped NumberField nonZeroDivisors
noncomputable section
namespace ExponentialCongruences

abbrev Idl (F : Type) [Field F] := Ideal (𝓞 F)

section Count
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]

def wt (I : Idl F) : ℝ := Ideal.absNorm I

lemma wt_mul (I J : Idl F) : wt (I * J) = wt I * wt J := by
  simp [wt]

lemma wt_pos {I : Idl F} (h : I ≠ 0) : 0 < wt I := by
  unfold wt
  exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h))

def Good (s : Finset (Idl F)) (I : Idl F) : Prop :=
  I ≠ 0 ∧ ∀ p ∈ s, ¬ p ∣ I

abbrev Box (s : Finset (Idl F)) (x : ℝ) := {I : Idl F // Good s I ∧ wt I ≤ x}

instance finiteBox (s : Finset (Idl F)) (x : ℝ) : Finite (Box s x) := by
  obtain ⟨n, hn⟩ := exists_nat_gt x
  apply Set.finite_coe_iff.mpr
  apply (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 F) n).subset
  intro I h
  exact_mod_cast (show (Ideal.absNorm I : ℝ) ≤ n from h.2.trans hn.le)

def count (s : Finset (Idl F)) (x : ℝ) : ℝ := Nat.card (Box s x)

lemma empty_count (F : Type) [Field F] [NumberField F] :
    Tendsto (fun x => count (∅ : Finset (Idl F)) x / x) atTop
      (𝓝 (dedekindZeta_residue F)) := by
  apply (NumberField.Ideal.tendsto_norm_le_div_atTop₀ F).congr
  intro x
  have e : {I : (Idl F)⁰ // (Ideal.absNorm (I : Idl F) : ℝ) ≤ x} ≃
      Box (∅ : Finset (Idl F)) x :=
    { toFun := fun I => ⟨I.1, ⟨nonZeroDivisors.ne_zero I.1.2, by simp⟩, I.2⟩
      invFun := fun I => ⟨⟨I.1, mem_nonZeroDivisors_of_ne_zero I.2.1.1⟩, I.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold count
  rw [Nat.card_congr e]

lemma delete_prime (s : Finset (Idl F)) (hs : ∀ q ∈ s, Prime q)
    {p : Idl F} (hp : Prime p) (hps : p ∉ s) (x : ℝ) :
    count s x = count (insert p s) x + count s (x / wt p) := by
  have hmul (I : Idl F) : Good s (I * p) ↔ Good s I := by
    constructor
    · intro h
      exact ⟨left_ne_zero_of_mul h.1, fun q hq hd => h.2 q hq (dvd_mul_of_dvd_left hd _)⟩
    · intro h
      refine ⟨mul_ne_zero h.1 hp.ne_zero, fun q hq hd => ?_⟩
      have hqp := ((hs q hq).dvd_or_dvd hd).resolve_left (h.2 q hq)
      exact hps ((associated_iff_eq.mp ((hs q hq).associated_of_dvd hp hqp)) ▸ hq)
  let f : Box (insert p s) x ⊕ Box s (x / wt p) → Box s x :=
    Sum.elim (fun I => ⟨I.1, ⟨I.2.1.1, fun q hq => I.2.1.2 q (Finset.mem_insert_of_mem hq)⟩,
      I.2.2⟩) (fun I => ⟨I.1 * p, (hmul _).mpr I.2.1, by
        rw [wt_mul]; exact (le_div_iff₀ (wt_pos hp.ne_zero)).mp I.2.2⟩)
  have hf : Function.Bijective f := by
    constructor
    · rintro (a | a) (b | b) h
      · exact congrArg Sum.inl (Subtype.ext (congrArg (fun z : Box s x => z.val) h))
      · have e : a.val = b.val * p := congrArg Subtype.val h
        exact (a.2.1.2 p (by simp) (by rw [e]; exact dvd_mul_left _ _)).elim
      · have e : b.val = a.val * p := congrArg Subtype.val h.symm
        exact (b.2.1.2 p (by simp) (by rw [e]; exact dvd_mul_left _ _)).elim
      · exact congrArg Sum.inr (Subtype.ext (mul_right_cancel₀ hp.ne_zero
          (show a.val * p = b.val * p from congrArg Subtype.val h)))
    · rintro ⟨I, hI, hle⟩
      by_cases hd : p ∣ I
      · obtain ⟨J, rfl⟩ := hd
        rw [mul_comm] at hI hle
        rw [wt_mul] at hle
        exact ⟨.inr ⟨J, (hmul J).mp hI, (le_div_iff₀ (wt_pos hp.ne_zero)).mpr hle⟩,
          Subtype.ext (mul_comm J p)⟩
      · refine ⟨.inl ⟨I, ⟨hI.1, ?_⟩, hle⟩, rfl⟩
        simpa only [Finset.forall_mem_insert] using And.intro hd hI.2
  unfold count
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_sum, Nat.cast_add]

lemma good_count (s : Finset (Idl F)) (hs : ∀ p ∈ s, Prime p) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun x => count s x / x) atTop (𝓝 c) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨_, dedekindZeta_residue_pos F, empty_count F⟩
  | @insert p s hps ih =>
    have hp := hs p (by simp)
    have hs' : ∀ q ∈ s, Prime q := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    obtain ⟨c, hc, ht⟩ := ih hs'
    have h := wt_pos hp.ne_zero
    have h1 : 1 < wt p := by
      have hn : Ideal.absNorm p ≠ 1 :=
        fun e => hp.not_isUnit (Ideal.isUnit_iff.mpr (Ideal.absNorm_eq_one_iff.mp e))
      have h0 : 0 < Ideal.absNorm p := (Nat.cast_pos (α := ℝ)).mp h
      unfold wt
      exact_mod_cast (show 1 < Ideal.absNorm p by omega)
    refine ⟨c - c / wt p, sub_pos.mpr ((div_lt_iff₀ h).mpr (by nlinarith)), ?_⟩
    apply (ht.sub ((ht.comp (tendsto_id.atTop_div_const h)).div_const (wt p))).congr
    intro x
    change count s x / x - count s (x / wt p) / (x / wt p) / wt p = _
    rw [delete_prime s hs' hp hps, div_div, div_mul_cancel₀ _ h.ne']
    ring

-- Two independently chosen ideal factors would force bounded harmonic sums.
lemma many (s : Finset (Idl F)) (hs : ∀ p ∈ s, Prime p)
    (f : Idl F → Idl F → Idl L)
    (hwt : ∀ I J, Good s I → Good s J → wt (f I J) = wt I * wt J)
    (hinj : ∀ I J A B, Good s I → Good s J → Good s A → Good s B →
      f I J = f A B → I = A ∧ J = B) : False := by
  obtain ⟨c, hc, ht⟩ := good_count s hs
  have bound (t : Finset {I // Good s I}) :
      ∑ I ∈ t, c / wt I.val ≤ dedekindZeta_residue L := by
    have lim (I : {I // Good s I}) :
        Tendsto (fun x => count s (x / wt I.val) / x) atTop (𝓝 (c / wt I.val)) := by
      have h := wt_pos I.2.1
      apply ((ht.comp (tendsto_id.atTop_div_const h)).div_const (wt I.val)).congr
      intro x
      change count s (x / wt I.val) / (x / wt I.val) / wt I.val = _
      rw [div_div, div_mul_cancel₀ _ h.ne']
    apply le_of_tendsto_of_tendsto (tendsto_finsetSum t fun I _ => lim I) (empty_count L)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [← Finset.sum_div]
    apply div_le_div_of_nonneg_right _ hx.le
    let g : (Σ I : ↥t, Box s (x / wt I.val.val)) → Box (∅ : Finset (Idl L)) x :=
      fun ⟨I,J⟩ => ⟨f I.val.val J.val, by
        have e := hwt _ _ I.val.2 J.2.1
        have h := wt_pos I.val.2.1
        refine ⟨⟨fun h0 => ?_, by simp⟩, ?_⟩
        · have hpos := mul_pos h (wt_pos J.2.1.1)
          rw [← e, h0] at hpos
          simp [wt] at hpos
        · rw [e, mul_comm]
          exact (le_div_iff₀ h).mp J.2.2⟩
    have hg : Function.Injective g := by
      rintro ⟨I,J⟩ ⟨A,B⟩ e
      obtain ⟨e₁,e₂⟩ := hinj _ _ _ _ I.val.2 J.2.1 A.val.2 B.2.1 (congrArg Subtype.val e)
      obtain rfl : I = A := Subtype.ext (Subtype.ext e₁)
      obtain rfl : J = B := Subtype.ext e₂
      rfl
    have hcard := Nat.card_le_card_of_injective g hg
    rw [Nat.card_sigma] at hcard
    unfold count
    rw [← Finset.sum_attach]
    exact_mod_cast hcard
  have big (n : ℕ) : ∃ t : Finset {I // Good s I}, n * (c * c / 4) ≤ ∑ I ∈ t, c / wt I.val := by
    induction n with
    | zero => exact ⟨∅, by simp⟩
    | succ n ih =>
      obtain ⟨t, ht'⟩ := ih
      obtain ⟨x, hx, hx', hx''⟩ := ((eventually_gt_atTop (0 : ℝ)).and
        ((ht.eventually (eventually_gt_nhds (show c / 2 < c by linarith))).and
        (eventually_gt_atTop ((t.card : ℝ) * 4 / c)))).exists
      have ha : x * (c / 2) < count s x := by
        rw [mul_comm]; exact (lt_div_iff₀ hx).mp hx'
      have hb := (div_lt_iff₀ hc).mp hx''
      let := Fintype.ofFinite (Box s x)
      let j : Box s x ↪ {I // Good s I} := ⟨fun I => ⟨I.1, I.2.1⟩,
        fun _ _ h => Subtype.ext (by simpa using h)⟩
      let r := Finset.univ.map j
      have hr : (r.card : ℝ) = count s x := by simp [r, count, Nat.card_eq_fintype_card]
      have hd : x * (c / 4) ≤ ((r \ t).card : ℝ) := by
        have he : (r.card : ℝ) ≤ ((r \ t).card : ℝ) + t.card := by
          exact_mod_cast (show r.card ≤ (r \ t).card + t.card from
            (Finset.card_le_card (show r ⊆ (r \ t) ∪ t by
              intro x hx
              by_cases hxt : x ∈ t
              · exact Finset.mem_union_right _ hxt
              · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxt⟩))).trans
              (Finset.card_union_le _ _))
        linarith
      have hl : c * c / 4 ≤ ∑ I ∈ r \ t, c / wt I.val := by
        calc
          _ = x * (c / 4) * (c / x) := by field_simp
          _ ≤ ((r \ t).card : ℝ) * (c / x) := mul_le_mul_of_nonneg_right hd (by positivity)
          _ = ∑ _I ∈ r \ t, c / x := by simp
          _ ≤ _ := by
            apply Finset.sum_le_sum
            intro I hI
            obtain ⟨J, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_sdiff.mp hI).1
            exact div_le_div_of_nonneg_left hc.le (wt_pos J.2.1.1) J.2.2
      refine ⟨t ∪ (r \ t), ?_⟩
      rw [Finset.sum_union (Finset.disjoint_sdiff), Nat.cast_succ, add_mul, one_mul]
      exact add_le_add ht' hl
  obtain ⟨n,hn⟩ := exists_nat_gt (dedekindZeta_residue L / (c * c / 4))
  obtain ⟨t,ht'⟩ := big n
  exact (not_lt_of_ge (ht'.trans (bound t))) ((div_lt_iff₀ (by positivity)).mp hn)

variable [Algebra F L]

def Lifted (p : Idl F) (Q : Idl L) : Prop :=
  Prime Q ∧ Q.under (𝓞 F) = p ∧ Ideal.absNorm Q = Ideal.absNorm p

-- Choose two different primes above each good prime and recover both factors.
lemma cannot_split (D : ℕ) (hD : D ≠ 0)
    (split : ∀ p : Idl F, Prime p → (D : 𝓞 F) ∉ p →
      ∃ Q T : Idl L, Lifted p Q ∧ Lifted p T ∧ Q ≠ T) : False := by
  let d : Idl F := Ideal.span {(D : 𝓞 F)}
  have hd : d ≠ 0 := by
    change Ideal.span {(D : 𝓞 F)} ≠ 0
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr hD
  let s := (normalizedFactors d).toFinset
  have hs (p) (hp : p ∈ s) := prime_of_normalized_factor p (Multiset.mem_toFinset.mp hp)
  have aux (p : Idl F) : ∃ Q T : Idl L, Prime p → p ∉ s →
      Lifted p Q ∧ Lifted p T ∧ Q ≠ T := by
    by_cases h : Prime p ∧ p ∉ s
    · obtain ⟨Q,T,e⟩ := split p h.1 (fun hm => h.2 (Multiset.mem_toFinset.mpr
        ((mem_normalizedFactors_iff hd).mpr ⟨h.1, Ideal.dvd_span_singleton.mpr hm⟩)))
      exact ⟨Q,T,fun _ _ => e⟩
    exact ⟨0,0,fun hp hps => (h ⟨hp,hps⟩).elim⟩
  choose a b hab using aux
  let u : Idl L → Idl F := fun Q => Q.under (𝓞 F)
  let P : Idl L → Prop := fun Q => Q = a (u Q)
  let M (I J : Idl F) := (normalizedFactors I).map a + (normalizedFactors J).map b
  have spec {I : Idl F} (h : Good s I) (p) (hp : p ∈ normalizedFactors I) :=
    hab p (prime_of_normalized_factor p hp) (fun hps =>
      h.2 p hps (dvd_of_mem_normalizedFactors hp))
  have recov {I J : Idl F} (hI : Good s I) (hJ : Good s J) :
      let m := normalizedFactors (M I J).prod
      ((m.filter P).map u).prod = I ∧ ((m.filter (fun q => ¬ P q)).map u).prod = J := by
    have ha (p) (hp : p ∈ normalizedFactors I) : P (a p) := by
      change a p = a ((a p).under (𝓞 F))
      rw [(spec hI p hp).1.2.1]
    have hb (p) (hp : p ∈ normalizedFactors J) : ¬ P (b p) := by
      change b p ≠ a ((b p).under (𝓞 F))
      rw [(spec hJ p hp).2.1.2.1]
      exact (spec hJ p hp).2.2.symm
    have hm : ∀ Q ∈ M I J, Prime Q := by
      intro Q hQ
      rcases Multiset.mem_add.mp hQ with h | h
      · obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.mp h
        exact (spec hI p hp).1.1
      · obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.mp h
        exact (spec hJ p hp).2.1.1
    dsimp only
    rw [normalizedFactors_prod_of_prime hm]
    unfold M
    simp only [Multiset.filter_add, Multiset.filter_map]
    rw [Multiset.filter_eq_self.mpr (show ∀ p ∈ normalizedFactors I, (P ∘ a) p from ha),
      Multiset.filter_eq_nil.mpr (show ∀ p ∈ normalizedFactors J, ¬ (P ∘ b) p from hb),
      Multiset.filter_eq_nil.mpr (show ∀ p ∈ normalizedFactors I, ¬ ((fun q => ¬ P q) ∘ a) p
        from fun p hp => not_not.mpr (ha p hp)),
      Multiset.filter_eq_self.mpr (show ∀ p ∈ normalizedFactors J, ((fun q => ¬ P q) ∘ b) p from hb)]
    simp only [Multiset.map_zero, add_zero, zero_add, Multiset.map_map]
    have ea : (normalizedFactors I).map (u ∘ a) = (normalizedFactors I).map id :=
      Multiset.map_congr rfl fun p hp => (spec hI p hp).1.2.1
    have eb : (normalizedFactors J).map (u ∘ b) = (normalizedFactors J).map id :=
      Multiset.map_congr rfl fun p hp => (spec hJ p hp).2.1.2.1
    rw [ea, eb, Multiset.map_id, Multiset.map_id]
    exact ⟨Ideal.prod_normalizedFactors_eq_self hI.1, Ideal.prod_normalizedFactors_eq_self hJ.1⟩
  apply many s hs (fun I J => (M I J).prod)
  · intro I J hI hJ
    unfold M
    rw [Multiset.prod_add, wt_mul]
    have eq (A : Idl F) (hA : Good s A) (g : Idl F → Idl L)
        (hg : ∀ p ∈ normalizedFactors A, Ideal.absNorm (g p) = Ideal.absNorm p) :
        wt ((normalizedFactors A).map g).prod = wt A := by
      unfold wt
      rw [map_multiset_prod, Multiset.map_map,
        Multiset.map_congr (f := Ideal.absNorm ∘ g) (g := Ideal.absNorm) rfl hg,
        ← map_multiset_prod, Ideal.prod_normalizedFactors_eq_self hA.1]
    rw [eq I hI a (fun p hp => (spec hI p hp).1.2.2),
        eq J hJ b (fun p hp => (spec hJ p hp).2.1.2.2)]
  · intro I J A B hI hJ hA hB e
    have h := recov hI hJ
    dsimp only at h e
    rw [e] at h
    exact ⟨h.1.symm.trans (recov hA hB).1, h.2.symm.trans (recov hA hB).2⟩
end Count

section Reduction
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
local instance (Q : Ideal (𝓞 L)) [Q.IsMaximal] : Field (𝓞 L ⧸ Q) := Ideal.Quotient.field Q

lemma clear (z : L) : ∃ d : ℕ, d ≠ 0 ∧ ∃ Z : 𝓞 L, (d : L) * z = Z := by
  obtain ⟨d,hd,Z,hZ,-⟩ := exists_nat_ne_zero_exists_integer_mul_eq_and_absNorm_span_eq_pow z
  exact ⟨d,hd,Z,hZ⟩

omit [NumberField L] in
lemma avoid {Q : Idl L} {d e : ℕ} (h : (d : 𝓞 L) ∉ Q) (he : e ∣ d) :
    (e : 𝓞 L) ∉ Q := fun hm => h (Q.mem_of_dvd (Nat.cast_dvd_cast he) hm)

def Local (u v : K) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (f : K →+* L), ∃ D : ℕ, D ≠ 0 ∧
    ∀ (Q : Idl L) [Q.IsMaximal], (D : 𝓞 L) ∉ Q →
    ∀ (m d e : ℕ) (X Y : 𝓞 L), m ≠ 0 → (d : 𝓞 L) ∉ Q → (e : 𝓞 L) ∉ Q →
      (X : L) ^ m = (d : L) ^ m * f u →
      (Y : L) ^ m = (e : L) ^ m * f v →
      ∃ n : ℤ, ((Ideal.Quotient.mk Q Y) / (e : 𝓞 L ⧸ Q)) ^ m =
        (((Ideal.Quotient.mk Q X) / (d : 𝓞 L ⧸ Q)) ^ m) ^ n ∧
        (Ideal.Quotient.mk Q X) / (d : 𝓞 L ⧸ Q) ≠ 0

lemma reduce_seq (R : Subring K) {N : ℕ} (hN : N ≠ 0)
    (hclear : ∀ x ∈ R, ∃ k : ℕ, IsIntegral ℤ ((N : K) ^ k * x))
    (U : Rˣ) (c t : R) (hc : c ≠ 0)
    (hz : ∀ P : Ideal R, P.IsPrime → P ≠ ⊥ → ∃ n : ℤ, c * (U ^ n).val - t ∈ P) :
    Local (U.val : K) ((t : K) / (c : K)) := by
  intro L _ _ f
  have hc' : f (c : K) ≠ 0 := (map_ne_zero_iff f f.injective).mpr
    (fun e => hc (Subtype.ext e))
  obtain ⟨a,ha,A,hA⟩ := clear (f (c : K))⁻¹
  refine ⟨N * a, mul_ne_zero hN ha, ?_⟩
  intro Q hQ hD m d e X Y hm hd he hX hY
  let v : HeightOneSpectrum (𝓞 L) := ⟨Q,hQ.isPrime,NeZero.ne _⟩
  let S := v.valuationSubringAtPrime L
  have : IsLocalization (Ideal.primeCompl Q) S := by
    change IsLocalization (Ideal.primeCompl v.asIdeal) (v.valuationSubringAtPrime L)
    exact Localization.subalgebra.isLocalization_ofField L v.asIdeal.primeCompl
      v.asIdeal.primeCompl_le_nonZeroDivisors
  let i : 𝓞 L →+* S := algebraMap (𝓞 L) S
  have hu : ∀ y : Q.primeCompl, IsUnit (Ideal.Quotient.mk Q y) := fun y =>
    isUnit_iff_ne_zero.mpr (fun h => y.2 (Ideal.Quotient.eq_zero_iff_mem.mp h))
  let r : S →+* 𝓞 L ⧸ Q := IsLocalization.lift hu
  have ri (z : 𝓞 L) : r (i z) = Ideal.Quotient.mk Q z := by
    change IsLocalization.lift hu ((algebraMap (𝓞 L) S) z) = Ideal.Quotient.mk Q z
    exact IsLocalization.lift_eq hu z
  have hv : v.valuation L (N : L) = 1 := by
    have h := le_antisymm (v.valuation_le_one (K := L) (N : 𝓞 L))
      (not_lt.mp (fun h => avoid hD (dvd_mul_right N a)
        ((v.valuation_lt_one_iff_mem (K := L) _).mp h)))
    simpa using h
  have mem (z : R) : f z.val ∈ S := by
    obtain ⟨k,hk⟩ := hclear z z.2
    have h := map_isIntegral_int f hk
    rw [map_mul, map_pow, map_natCast] at h
    have h' := v.valuation_le_one (K := L) (⟨(N : L) ^ k * f z.val,h⟩ : 𝓞 L)
    change v.valuation L ((N : L) ^ k * f z.val) ≤ 1 at h'
    rw [map_mul, map_pow, hv, one_pow, one_mul] at h'
    unfold S
    rw [HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
    exact h'
  let g : R →+* S := (f.comp R.subtype).codRestrict S.toSubring mem
  let b := r.comp g
  have cast_ne {l : ℕ} (hl : (l : 𝓞 L) ∉ Q) : (l : 𝓞 L ⧸ Q) ≠ 0 := by
    rw [← map_natCast (Ideal.Quotient.mk Q)]
    exact fun h => hl (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hc0 : b c ≠ 0 := by
    have h : g c * i A = (a : S) := by
      apply Subtype.ext
      change f (c : K) * (A : L) = (a : L)
      rw [← hA, mul_left_comm, mul_inv_cancel₀ hc', mul_one]
    have h' := congrArg r h
    rw [map_mul, map_natCast] at h'
    exact left_ne_zero_of_mul (show r (g c) * r (i A) ≠ 0 by
      rw [h']; exact cast_ne (avoid hD (dvd_mul_left a N)))
  have hp : RingHom.ker b ≠ ⊥ := by
    intro h
    have hinj := (RingHom.injective_iff_ker_eq_bot b).mpr h
    have := Finite.of_injective (fun n : ℕ => b (n : R))
      (fun _ _ heq => Nat.cast_injective (hinj heq))
    exact not_finite ℕ
  obtain ⟨n,hn⟩ := hz _ (RingHom.ker_isPrime b) hp
  have be := (RingHom.sub_mem_ker_iff b).mp hn
  have bz : b (U ^ n).val = (b U.val) ^ n := by
    have h := Units.val_zpow_eq_zpow_val (Units.map (b : R →* 𝓞 L ⧸ Q) U) n
    rw [← map_zpow] at h
    exact h
  rw [map_mul, bz] at be
  have ex : i X ^ m = (d : S) ^ m * g U.val := by
    apply Subtype.ext
    exact hX
  have ey : i Y ^ m * g c = (e : S) ^ m * g t := by
    apply Subtype.ext
    change (Y : L) ^ m * f (c : K) = (e : L) ^ m * f (t : K)
    rw [hY, map_div₀, mul_assoc, div_mul_cancel₀ _ hc']
  have ex' := congrArg r ex
  have ey' := congrArg r ey
  rw [map_pow, ri, map_mul, map_pow, map_natCast] at ex'
  rw [map_mul, map_pow, ri, map_mul, map_pow, map_natCast] at ey'
  have hx : (Ideal.Quotient.mk Q X / (d : 𝓞 L ⧸ Q)) ^ m = b U.val := by
    change _ = r (g U.val)
    rw [div_pow, ex', mul_div_cancel_left₀ _ (pow_ne_zero _ (cast_ne hd))]
  refine ⟨n, ?_, fun h => ?_⟩
  · rw [hx, div_pow]
    apply (div_eq_iff (pow_ne_zero _ (cast_ne he))).mpr
    apply mul_right_cancel₀ hc0
    change Ideal.Quotient.mk Q Y ^ m * r (g c) = _
    rw [ey']
    change (e : 𝓞 L ⧸ Q) ^ m * b t = _
    rw [← be]
    ring
  · rw [h, zero_pow hm] at hx
    exact (U.isUnit.map b).ne_zero hx.symm
end Reduction

section Splitting
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] [FiniteDimensional F L] [IsGalois F L]
local instance (Q : Ideal (𝓞 F)) [Q.IsMaximal] : Field (𝓞 F ⧸ Q) := Ideal.Quotient.field Q
local instance (Q : Ideal (𝓞 L)) [Q.IsMaximal] : Field (𝓞 L ⧸ Q) := Ideal.Quotient.field Q

lemma cardinal_bound (E : Type) [Field E] [Finite E] (q : ℕ) (hq : 1 < q)
    (h : ∀ x : E, x ^ q = x) : Nat.card E ≤ q := by
  let := Fintype.ofFinite E
  have hd := (FiniteField.forall_pow_eq_one_iff E (q-1)).mp (by
    intro x
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    apply mul_right_cancel₀ x.ne_zero
    rw [← pow_succ, Nat.sub_add_cancel (by omega), h, one_mul])
  rw [Nat.card_eq_fintype_card]
  have := Nat.le_of_dvd (show 0 < q-1 by omega) hd
  omega

omit [FiniteDimensional F L] in
lemma frob_card (Q : Idl L) [hQ : Q.IsMaximal]
    (hp : (Q.under (𝓞 F)).IsMaximal)
    (h : IsArithFrobAt (𝓞 F) (1 : Gal(L/F)) Q) :
    Ideal.absNorm Q = Ideal.absNorm (Q.under (𝓞 F)) := by
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  change Nat.card (𝓞 L ⧸ Q) = Nat.card (𝓞 F ⧸ Q.under (𝓞 F))
  apply le_antisymm
  · apply cardinal_bound
    · let := Fintype.ofFinite (𝓞 F ⧸ Q.under (𝓞 F))
      rw [Nat.card_eq_fintype_card]
      exact Fintype.one_lt_card
    intro x
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    have h' : Ideal.Quotient.mk Q ((1 : Gal(L/F)) • a) =
        Ideal.Quotient.mk Q a ^ Nat.card (𝓞 F ⧸ Q.under (𝓞 F)) := h.mk_apply a
    rw [one_smul] at h'
    exact h'.symm
  · exact Nat.card_le_card_of_injective _ (Ideal.algebraMap_quotient_injective
      (R := 𝓞 F) (I := Q))

lemma frob_trivial (D : ℕ) (hD : D ≠ 0)
    (h : ∀ (Q : Idl L) [Q.IsMaximal], (Q.under (𝓞 F)).IsMaximal →
      (D : 𝓞 L) ∉ Q → ∀ σ : Gal(L/F), IsArithFrobAt (𝓞 F) σ Q → σ = 1)
    (τ : Gal(L/F)) : τ = 1 := by
  by_contra hτ
  apply cannot_split (F := F) (L := L) D hD
  intro p hp hdp
  have hp' := Ideal.isPrime_of_prime hp
  have hpm := hp'.isMaximal hp.ne_zero
  obtain ⟨Q,hQ⟩ := (inferInstance : Nonempty (p.primesOver (𝓞 L))).some
  have eq : Q.under (𝓞 F) = p := hQ.2.over.symm
  have hqm := hQ.1.isMaximal (Ideal.ne_bot_of_mem_primesOver hp.ne_zero hQ)
  have aux (T : Idl L) [T.IsMaximal] (ht : T.under (𝓞 F) = p) :
      Lifted p T ∧ ∀ σ : Gal(L/F), IsArithFrobAt (𝓞 F) σ T → σ = 1 := by
    have hm : (T.under (𝓞 F)).IsMaximal := ht.symm ▸ hpm
    have hd : (D : 𝓞 L) ∉ T := by
      rw [← map_natCast (algebraMap (𝓞 F) (𝓞 L))]
      change (D : 𝓞 F) ∉ T.under (𝓞 F)
      rwa [ht]
    have hh := h T hm hd
    obtain ⟨σ,hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 F) Gal(L/F) T
    rw [hh σ hσ] at hσ
    exact ⟨⟨Ideal.prime_of_isPrime (NeZero.ne _) inferInstance, ht,
      (frob_card T hm hσ).trans (congrArg _ ht)⟩,hh⟩
  let g := MulSemiringAction.toAlgHom (𝓞 F) (𝓞 L) τ
  let T := Q.comap g.toRingHom
  have ht : T.under (𝓞 F) = p := by
    rw [← eq]
    ext z
    change g (algebraMap (𝓞 F) (𝓞 L) z) ∈ Q ↔ algebraMap (𝓞 F) (𝓞 L) z ∈ Q
    rw [g.commutes]
  have ht' : T ∈ p.primesOver (𝓞 L) := ⟨Ideal.comap_isPrime _ _, ⟨ht.symm⟩⟩
  have htm := ht'.1.isMaximal (Ideal.ne_bot_of_mem_primesOver hp.ne_zero ht')
  obtain ⟨liftQ,hfix⟩ := aux Q eq
  refine ⟨Q,T,liftQ,(aux T ht).1,fun he => hτ (hfix τ ?_)⟩
  have hm : (Q.under (𝓞 F)).IsMaximal := eq.symm ▸ hpm
  let ι := algebraMap (𝓞 F ⧸ Q.under (𝓞 F)) (𝓞 L ⧸ Q)
  have eqc : Nat.card (𝓞 F ⧸ Q.under (𝓞 F)) = Nat.card (𝓞 L ⧸ Q) := by
    have h' := liftQ.2.2
    rw [← eq, Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply,
      Submodule.cardQuot_apply] at h'
    exact h'.symm
  have surj := ((Nat.bijective_iff_injective_and_card ι).mpr
    ⟨Ideal.algebraMap_quotient_injective,eqc⟩).2
  intro z
  obtain ⟨w,hw⟩ := surj (Ideal.Quotient.mk Q z)
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective w
  change Ideal.Quotient.mk Q (algebraMap (𝓞 F) (𝓞 L) a) = _ at hw
  have hz : z - algebraMap (𝓞 F) (𝓞 L) a ∈ T := by
    rw [← he]
    exact Ideal.Quotient.eq.mp hw.symm
  change g (z - algebraMap (𝓞 F) (𝓞 L) a) ∈ Q at hz
  rw [map_sub, g.commutes] at hz
  apply Ideal.Quotient.eq.mp
  rw [map_pow, eqc, ← hw]
  let := Fintype.ofFinite (𝓞 L ⧸ Q)
  have hpow := FiniteField.pow_card (Ideal.Quotient.mk Q (algebraMap (𝓞 F) (𝓞 L) a))
  rw [← Nat.card_eq_fintype_card] at hpow
  rw [hpow]
  exact Ideal.Quotient.eq.mpr hz

omit [NumberField F] [IsGalois F L] in
lemma detect (Y : 𝓞 L) (gen : ∀ σ : Gal(L/F), σ • Y = Y → σ = 1) :
    ∃ B : ℕ, B ≠ 0 ∧ ∀ (Q : Idl L), (B : 𝓞 L) ∉ Q →
      ∀ σ : Gal(L/F), Ideal.Quotient.mk Q (σ • Y) = Ideal.Quotient.mk Q Y → σ = 1 := by
  let b (σ : Gal(L/F)) := Ideal.absNorm (Ideal.span {σ • Y - Y})
  let := Fintype.ofFinite Gal(L/F)
  let s := Finset.univ.erase (1 : Gal(L/F))
  refine ⟨∏ σ ∈ s, b σ, Finset.prod_ne_zero_iff.mpr ?_, ?_⟩
  · intro σ hσ
    unfold b
    rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot, sub_eq_zero]
    exact fun e => (Finset.mem_erase.mp hσ).1 (gen σ e)
  intro Q hQ σ e
  by_contra hσ
  refine avoid hQ (Finset.dvd_prod_of_mem b (show σ ∈ s by simp [s,hσ])) ?_
  exact ((Ideal.span_singleton_le_iff_mem (I := Q)).mpr (Ideal.Quotient.eq.mp e))
    (Ideal.absNorm_mem (Ideal.span {σ • Y - Y}))
end Splitting

lemma zpow_pow {A : Type} [Field A] (x : A) (i : ℤ) (k : ℕ) :
    (x ^ i) ^ k = (x ^ k) ^ i := by
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]

lemma pow_pred {A : Type} [Field A] {x : A} {q : ℕ}
    (hq : 0 < q) (hx : x ≠ 0) (h : x ^ q = x) : x ^ (q-1) = 1 := by
  apply mul_right_cancel₀ hx
  rw [← pow_succ, Nat.sub_add_cancel hq, h, one_mul]

lemma transfer_pow {A : Type} [Field A] {x y : A} {q m : ℕ}
    (hq : 0 < q) (hd : m ∣ q - 1) (hx : x ≠ 0) (h : x ^ q = x)
    (n : ℤ) (e : y ^ m = (x ^ m) ^ n) : y ^ q = y := by
  obtain ⟨r,hr⟩ := hd
  have hy : y ^ (q-1) = 1 := by
    rw [hr, pow_mul, e, zpow_pow, ← pow_mul, ← hr, pow_pred hq hx h, one_zpow]
  calc
    _ = y ^ (q-1+1) := by rw [Nat.sub_add_cancel hq]
    _ = y := by rw [pow_succ, hy, one_mul]

section Root
variable {K F L : Type} [Field K] [NumberField K] [Field F] [NumberField F]
  [Field L] [NumberField L] [Algebra F L] [IsGalois F L]
local instance (Q : Ideal (𝓞 F)) [Q.IsMaximal] : Field (𝓞 F ⧸ Q) := Ideal.Quotient.field Q
local instance (Q : Ideal (𝓞 L)) [Q.IsMaximal] : Field (𝓞 L ⧸ Q) := Ideal.Quotient.field Q

-- A local power relation forces the radical generator to be fixed by Frobenius.
omit [NumberField K] in
lemma fix_generator {u v : K} (hl : Local u v) (f : K →+* L)
    {m : ℕ} [NeZero m] {x y ζ : L}
    (hx : x ^ m = f u) (hy : y ^ m = f v) (hz : IsPrimitiveRoot ζ m)
    (fx : ∀ σ : Gal(L/F), σ x = x) (fz : ∀ σ : Gal(L/F), σ ζ = ζ)
    (gen : ∀ σ : Gal(L/F), σ y = y → σ = 1) (τ : Gal(L/F)) : τ = 1 := by
  obtain ⟨D,hD,h⟩ := hl L f
  obtain ⟨d,hd,X,hX⟩ := clear x
  obtain ⟨e,he,Y,hY⟩ := clear y
  have gen' (σ : Gal(L/F)) (hσ : σ • Y = Y) : σ = 1 := by
    have h' : σ (Y : L) = Y := congrArg (fun w : 𝓞 L => (w : L)) hσ
    rw [← hY, map_mul, map_natCast] at h'
    exact gen σ (mul_left_cancel₀ (Nat.cast_ne_zero.mpr he) h')
  obtain ⟨B,hB,hb⟩ := detect Y gen'
  apply frob_trivial (F := F) (L := L) (D * d * e * m * B) (by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hD hd) he) (NeZero.ne m)) hB) _ τ
  intro Q hQ hp ha σ hσ
  have h1 := avoid ha (dvd_mul_right (D * d * e * m) B)
  have hm := avoid h1 (dvd_mul_left m _)
  have h2 := avoid h1 (dvd_mul_right (D * d * e) m)
  have he' := avoid h2 (dvd_mul_left e _)
  have h3 := avoid h2 (dvd_mul_right (D * d) e)
  have hd' := avoid h3 (dvd_mul_left d _)
  obtain ⟨n,hn,hne⟩ := h Q (avoid h3 (dvd_mul_right D d)) m d e X Y (NeZero.ne _) hd' he'
    (by rw [← hX, mul_pow, hx]) (by rw [← hY, mul_pow, hy])
  let q := Nat.card (𝓞 F ⧸ Q.under (𝓞 F))
  have hq : 0 < q := hσ.card_pos
  let Z : 𝓞 L := ⟨ζ,hz.isIntegral (NeZero.pos _)⟩
  have hZ : Z ^ m = 1 := by
    apply Subtype.ext
    exact hz.pow_eq_one
  have hζ : ζ ^ q = ζ := by
    have heq : σ • Z = Z ^ q := hσ.apply_of_pow_eq_one hZ hm
    have hz' : σ ζ = ζ ^ q := congrArg (fun w : 𝓞 L => (w : L)) heq
    exact hz'.symm.trans (fz σ)
  have hdv := (hz.pow_eq_one_iff_dvd _).mp (pow_pred hq (hz.ne_zero (NeZero.ne _)) hζ)
  let π := Ideal.Quotient.mk Q
  have fix (a : 𝓞 L) (hfix : σ (a : L) = a) : π a ^ q = π a := by
    have ha' : σ • a = a := Subtype.ext hfix
    exact (hσ.mk_apply a).symm.trans (congrArg π ha')
  have cast (l : ℕ) : (l : 𝓞 L ⧸ Q) ^ q = l := by
    have h' := fix (l : 𝓞 L) (by change σ (l : L) = (l : L); rw [map_natCast])
    rwa [map_natCast] at h'
  have fx' : (π X / (d : 𝓞 L ⧸ Q)) ^ q = π X / (d : 𝓞 L ⧸ Q) := by
    rw [div_pow, cast, fix X (by rw [← hX, map_mul, map_natCast, fx σ])]
  have fy := transfer_pow hq hdv hne fx' n hn
  have he0 : (e : 𝓞 L ⧸ Q) ≠ 0 := by
    rw [← map_natCast π]
    exact fun hh => he' (Ideal.Quotient.eq_zero_iff_mem.mp hh)
  rw [div_pow, cast] at fy
  apply hb Q (avoid ha (by simp)) σ
  exact (hσ.mk_apply Y).trans ((div_left_inj' he0).mp fy)
end Root

section Descent
open IntermediateField Polynomial
variable {K : Type} [Field K] [NumberField K] {u v : K}

lemma root_fixed (hl : Local u v) {m : ℕ} [NeZero m] {x y ζ : (AlgebraicClosure K)}
    (hx : x ^ m = algebraMap K (AlgebraicClosure K) u) (hy : y ^ m = algebraMap K (AlgebraicClosure K) v)
    (hz : IsPrimitiveRoot ζ m) (σ : Gal((AlgebraicClosure K)/K)) (hσ : σ ζ = ζ) (hσx : σ x = x) :
    σ y = y := by
  let F := IntermediateField.adjoin K ({x,ζ} : Set (AlgebraicClosure K))
  have : FiniteDimensional K F := finiteDimensional_adjoin_pair
    (Algebra.IsIntegral.isIntegral x) (Algebra.IsIntegral.isIntegral ζ)
  have : NumberField F := NumberField.of_module_finite K F
  let L := IntermediateField.adjoin F ({y} : Set (AlgebraicClosure K))
  have hi : IsIntegral F y := (show IsIntegral K y from Algebra.IsIntegral.isIntegral y).tower_top
  let pb := IntermediateField.adjoin.powerBasis hi
  have : FiniteDimensional F L := pb.finite
  have : NumberField L := NumberField.of_module_finite F L
  let xx : F := ⟨x, subset_adjoin _ _ (by simp)⟩
  let zz : F := ⟨ζ, subset_adjoin _ _ (by simp)⟩
  let z := algebraMap F L zz
  let a := algebraMap F L xx
  let b : L := pb.gen
  let f := (algebraMap F L).comp (algebraMap K F)
  have ez : IsPrimitiveRoot z m := (show IsPrimitiveRoot zz m from
    (show IsPrimitiveRoot (F.val zz) m from hz).of_map_of_injective F.val.injective).map_of_injective (algebraMap F L).injective
  have ex : a ^ m = f u := by
    apply L.val.injective
    rw [map_pow]
    exact hx
  have ey : b ^ m = f v := by
    apply L.val.injective
    rw [map_pow]
    exact hy
  let P : Polynomial F := X ^ m - C (algebraMap K F v)
  have : IsSplittingField F L P := by
    constructor
    · simp only [P, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
      exact X_pow_sub_C_splits_of_isPrimitiveRoot ez ey
    · have hm : b ∈ P.rootSet L := by
        rw [mem_rootSet]
        refine ⟨X_pow_sub_C_ne_zero (NeZero.pos _) _, ?_⟩
        simp only [P, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero]
        exact ey
      apply top_unique
      calc
        ⊤ = Algebra.adjoin F ({b} : Set L) := pb.adjoin_gen_eq_top.symm
        _ ≤ _ := Algebra.adjoin_mono (Set.singleton_subset_iff.mpr hm)
  have : Normal F L := Normal.of_isSplittingField P
  have : IsGalois F L := isGalois_iff.mpr ⟨inferInstance,inferInstance⟩
  have gen (τ : Gal(L/F)) (hτ : τ b = b) : τ = 1 := by
    have hh : τ.toAlgHom = (1 : Gal(L/F)).toAlgHom := by
      apply pb.algHom_ext
      exact hτ
    exact AlgEquiv.coe_toAlgHom_injective hh
  have hb : b ∈ Set.range (algebraMap F L) := by
    apply (IsGalois.mem_range_algebraMap_iff_fixed (F := F) (E := L) b).mpr
    intro τ
    exact congrArg (fun g : Gal(L/F) => g b)
      (fix_generator hl f ex ey ez (fun t => t.commutes _) (fun t => t.commutes _) gen τ)
  obtain ⟨w,hw⟩ := hb
  have hw' : (w : (AlgebraicClosure K)) = y := congrArg L.val hw
  have hyF : y ∈ F := hw' ▸ w.2
  refine IntermediateField.adjoin_induction K (p := fun r _ => σ r = r) ?_
    (fun t => σ.commutes t) (fun _ _ _ _ h g => by rw [map_add,h,g])
    (fun _ _ h => by rw [map_inv₀,h]) (fun _ _ _ _ h g => by rw [map_mul,h,g]) hyF
  intro r hr
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl
  · exact hσx
  · exact hσ
end Descent

section Characters
variable {K : Type} [Field K] [NumberField K]

def Fixed (m : ℕ) (w : (AlgebraicClosure K)) : Prop :=
  ∀ σ : Gal((AlgebraicClosure K)/K), (∀ t : (AlgebraicClosure K), t ^ m = 1 → σ t = t) → σ w = w

def stab (ζ : (AlgebraicClosure K)) : Subgroup (Gal((AlgebraicClosure K)/K)) where
  carrier := {σ | σ ζ = ζ}
  one_mem' := rfl
  mul_mem' := by
    intro σ τ h k
    change σ (τ ζ) = ζ
    exact (congrArg σ k).trans h
  inv_mem' := by
    intro σ h
    change σ.symm ζ = ζ
    exact σ.symm_apply_eq.mpr (Eq.symm h)

omit [NumberField K] in
lemma ratio {m : ℕ} {x : (AlgebraicClosure K)} (hx : x ≠ 0) (h : ∀ σ : Gal((AlgebraicClosure K)/K), σ (x ^ m) = x ^ m)
    (σ : Gal((AlgebraicClosure K)/K)) : (σ x / x) ^ m = 1 := by
  rw [div_pow, ← map_pow, h, div_self (pow_ne_zero _ hx)]

def character {m : ℕ} [NeZero m] {ζ : (AlgebraicClosure K)} (hz : IsPrimitiveRoot ζ m)
    {x : (AlgebraicClosure K)} (hx : x ≠ 0) (h : ∀ σ : Gal((AlgebraicClosure K)/K), σ (x ^ m) = x ^ m) :
    stab ζ →* rootsOfUnity m (AlgebraicClosure K) where
  toFun := fun σ => rootsOfUnity.mkOfPowEq _ (ratio hx h σ.val)
  map_one' := by
    apply rootsOfUnity.coe_injective
    exact div_self hx
  map_mul' := by
    intro σ τ
    apply rootsOfUnity.coe_injective
    change σ.val (τ.val x) / x = σ.val x / x * (τ.val x / x)
    obtain ⟨i,-,hi⟩ := hz.eq_pow_of_pow_eq_one (ratio hx h τ.val)
    have eq : σ.val (τ.val x / x) = τ.val x / x := by
      rw [← hi, map_pow, show σ.val ζ = ζ from σ.2]
    rw [map_div₀] at eq
    rw [← eq]
    have hσ := (map_ne_zero_iff σ.val σ.val.injective).mpr hx
    field_simp

lemma character_power {m : ℕ} [NeZero m] {A : Type} [Group A]
    (r s : A →* rootsOfUnity m (AlgebraicClosure K)) (ker : ∀ a, r a = 1 → s a = 1) :
    ∃ b < m, ∀ a, s a = r a ^ b := by
  have congr (a b : A) (h : r a = r b) : s a = s b := by
    have := ker (a * b⁻¹) (by rw [map_mul, map_inv, h, mul_inv_cancel])
    rwa [map_mul, map_inv, mul_inv_eq_one] at this
  obtain ⟨w,hw⟩ := IsCyclic.exists_monoid_generator (α := r.range)
  obtain ⟨a,rfl⟩ := r.rangeRestrict_surjective w
  have hall (t : A) : ∃ i : ℕ, r a ^ i = r t := by
    obtain ⟨i,hi⟩ := hw (r.rangeRestrict t)
    change r.rangeRestrict a ^ i = r.rangeRestrict t at hi
    have hi' := congrArg (fun z : r.range => z.val) hi
    rw [Subgroup.coe_pow] at hi'
    exact ⟨i,hi'⟩
  have he : (s a).val.val ^ orderOf (r a).val.val = 1 := by
    let d := orderOf (r a).val.val
    have hr : r (a ^ d) = 1 := by
      rw [map_pow]
      apply rootsOfUnity.coe_injective
      dsimp only
      rw [rootsOfUnity.coe_pow]
      exact pow_orderOf_eq_one _
    have hs := ker _ hr
    rw [map_pow] at hs
    exact (rootsOfUnity.coe_pow (s a) d).symm.trans
      (congrArg (fun z : rootsOfUnity m (AlgebraicClosure K) => z.val.val) hs)
  have hm : (r a).val.val ^ m = 1 := (mem_rootsOfUnity' _ _).mp (r a).2
  have hd : orderOf (r a).val.val ∣ m := orderOf_dvd_of_pow_eq_one hm
  have hp := Nat.pos_of_dvd_of_pos hd (NeZero.pos m)
  let : NeZero (orderOf (r a).val.val) := ⟨hp.ne'⟩
  obtain ⟨b,hb,hb'⟩ := (IsPrimitiveRoot.orderOf (r a).val.val).eq_pow_of_pow_eq_one he
  have hs : s a = r a ^ b := by
    apply rootsOfUnity.coe_injective
    dsimp only
    rw [rootsOfUnity.coe_pow]
    exact hb'.symm
  refine ⟨b,hb.trans_le (Nat.le_of_dvd (NeZero.pos _) hd),fun t => ?_⟩
  obtain ⟨i,hi⟩ := hall t
  rw [congr t (a ^ i) (by rw [map_pow,hi]), map_pow, hs, ← hi, pow_right_comm]

lemma kummer {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) (hl : Local u v)
    (m : ℕ) [NeZero m] :
    ∃ b < m, ∃ w : (AlgebraicClosure K), Fixed m w ∧ w ^ m = algebraMap K (AlgebraicClosure K) (v / u ^ b) := by
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) m
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) u) (NeZero.pos m)
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) v) (NeZero.pos m)
  have hx0 : x ≠ 0 := fun e => (map_ne_zero_iff _ (algebraMap K (AlgebraicClosure K)).injective).mpr hu
    (by rw [← hx, e, zero_pow (NeZero.ne _)])
  have hy0 : y ≠ 0 := fun e => (map_ne_zero_iff _ (algebraMap K (AlgebraicClosure K)).injective).mpr hv
    (by rw [← hy, e, zero_pow (NeZero.ne _)])
  let r := character hζ hx0 (fun σ => by rw [hx,σ.commutes])
  let s := character hζ hy0 (fun σ => by rw [hy,σ.commutes])
  have ker (a : stab ζ) (ha : r a = 1) : s a = 1 := by
    have e : a.val x / x = 1 := congrArg (fun z : rootsOfUnity m (AlgebraicClosure K) => z.val.val) ha
    have h := root_fixed hl hx hy hζ a.val a.2 ((div_eq_one_iff_eq hx0).mp e)
    apply rootsOfUnity.coe_injective
    change a.val y / y = 1
    rw [h, div_self hy0]
  obtain ⟨b,hb,hs⟩ := character_power r s ker
  refine ⟨b,hb,y / x ^ b,?_,?_⟩
  · intro σ hσ
    let a : stab ζ := ⟨σ,hσ ζ hζ.pow_eq_one⟩
    have eq := congrArg (fun z : rootsOfUnity m (AlgebraicClosure K) => z.val.val) (hs a)
    change (s a).val.val = (r a ^ b).val.val at eq
    rw [rootsOfUnity.coe_pow] at eq
    change σ y / y = (σ x / x) ^ b at eq
    rw [div_pow] at eq
    rw [map_div₀, map_pow]
    exact (div_eq_div_iff (pow_ne_zero _ ((map_ne_zero_iff σ σ.injective).mpr hx0))
      (pow_ne_zero _ hx0)).mpr (by
        rw [mul_comm y]
        exact (div_eq_div_iff hy0 (pow_ne_zero _ hx0)).mp eq)
  · rw [div_pow, pow_right_comm x, hx, hy, map_div₀, map_pow]

open Height

lemma torsion_bound (K : Type) [Field K] [NumberField K] :
    ∃ C : ℕ, 0 < C ∧ ∀ x : K, ∀ n : ℕ, 0 < n → x ^ n = 1 → x ^ C = 1 := by
  let s := {x : K | logHeight₁ x ≤ 0}
  have hs : s.Finite := finite_setOfPred_logHeight₁_le K 0
  let := hs.fintype
  let b (x : s) := if orderOf x.val = 0 then 1 else orderOf x.val
  refine ⟨∏ x : s, b x, Finset.prod_pos (fun i _ => ?_), ?_⟩
  · unfold b
    split <;> omega
  intro x n hn he
  have hx : x ∈ s := by
    have h := logHeight₁_pow x n
    rw [he,logHeight₁_one] at h
    have : (0 : ℝ) < n := by positivity
    change logHeight₁ x ≤ 0
    nlinarith
  have hd := orderOf_dvd_of_pow_eq_one he
  have ho : orderOf x ≠ 0 := (Nat.pos_of_dvd_of_pos hd hn).ne'
  apply orderOf_dvd_iff_pow_eq_one.mp
  simpa only [b, if_neg ho] using Finset.dvd_prod_of_mem b (Finset.mem_univ (⟨x,hx⟩ : s))

-- The least exponent descending modulo m-th powers divides the torsion bound.
lemma sah {m : ℕ} [NeZero m] {w : (AlgebraicClosure K)} (hw : w ≠ 0) (hf : Fixed m w)
    (hm : ∀ σ : Gal((AlgebraicClosure K)/K), σ (w ^ m) = w ^ m)
    {C : ℕ} (hc : ∀ x : K, ∀ n : ℕ, 0 < n → x ^ n = 1 → x ^ C = 1) :
    ∃ A : K, (algebraMap K (AlgebraicClosure K) A) ^ m = (w ^ m) ^ C := by
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) m
  let P (i : ℕ) := ∃ A : K, (algebraMap K (AlgebraicClosure K) A) ^ m = (w ^ m) ^ i
  have pm : P m := by
    obtain ⟨A,hA⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (w ^ m)).mpr hm
    exact ⟨A,by rw [hA]⟩
  have ex : ∃ i, 0 < i ∧ P i := ⟨m, NeZero.pos _, pm⟩
  let d := Nat.find ex
  obtain ⟨hd,A,hA⟩ : 0 < d ∧ P d := Nat.find_spec ex
  have divides (i : ℕ) (hi : P i) : d ∣ i := by
    apply Nat.dvd_of_mod_eq_zero
    by_contra hn
    have hp : P (i % d) := by
      obtain ⟨B,hB⟩ := hi
      refine ⟨B / A ^ (i / d), ?_⟩
      rw [map_div₀,map_pow,div_pow,pow_right_comm (algebraMap K (AlgebraicClosure K) A), hA,hB]
      have hden : ((w ^ m) ^ d) ^ (i / d) ≠ 0 :=
        pow_ne_zero _ (pow_ne_zero _ (pow_ne_zero _ hw))
      rw [div_eq_iff hden]
      have hq : ((w ^ m) ^ d) ^ (i / d) = (w ^ m) ^ (d * (i / d)) := by rw [← pow_mul]
      rw [hq, ← pow_add, Nat.mod_add_div]
    exact (Nat.not_le_of_lt (Nat.mod_lt _ hd)) (Nat.find_min' ex ⟨Nat.pos_of_ne_zero hn,hp⟩)
  have hζ0 := hζ.ne_zero (NeZero.ne m)
  have act (σ : Gal((AlgebraicClosure K)/K)) : ∃ a : ℕ, d ∣ a ∧ σ ζ / ζ = ζ ^ a := by
    obtain ⟨a,-,ha⟩ := hζ.eq_pow_of_pow_eq_one (ratio hζ0
      (fun t : Gal((AlgebraicClosure K)/K) => by rw [hζ.pow_eq_one,map_one]) σ)
    refine ⟨a, divides a ?_, ha.symm⟩
    let r := σ w / w
    have hr : r ^ m = 1 := ratio hw hm σ
    have fixed : ∀ τ : Gal((AlgebraicClosure K)/K), τ (w ^ a / r) = w ^ a / r := by
      intro τ
      have comm : τ (σ w) = σ (τ w) := by
        have hc' : τ (σ ζ) = σ (τ ζ) := by
          obtain ⟨j,-,hj⟩ := hζ.eq_pow_of_pow_eq_one (show τ ζ ^ m = 1 by
            rw [← map_pow,hζ.pow_eq_one,map_one])
          obtain ⟨k,-,hk⟩ := hζ.eq_pow_of_pow_eq_one (show σ ζ ^ m = 1 by
            rw [← map_pow,hζ.pow_eq_one,map_one])
          rw [← hk,← hj,map_pow,map_pow,← hj,← hk,pow_right_comm]
        have h := hf ((σ * τ)⁻¹ * (τ * σ)) (by
          intro t ht
          obtain ⟨i,-,rfl⟩ := hζ.eq_pow_of_pow_eq_one ht
          rw [map_pow]
          change (σ * τ).symm (τ (σ ζ)) ^ i = _
          rw [hc']
          exact congrArg (fun z => z ^ i) ((σ * τ).symm_apply_apply ζ))
        exact (σ * τ).symm_apply_eq.mp h
      obtain ⟨i,-,hi⟩ := hζ.eq_pow_of_pow_eq_one (ratio hw hm τ)
      have eq : σ (τ w / w) / (τ w / w) = (τ w / w) ^ a := by
        rw [← hi,map_pow,← div_pow,← ha,pow_right_comm]
      rw [map_div₀, ← comm] at eq
      have h1 := (map_ne_zero_iff τ τ.injective).mpr hw
      have h2 := (map_ne_zero_iff σ σ.injective).mpr hw
      have h3 := (map_ne_zero_iff τ τ.injective).mpr h2
      rw [map_div₀, map_pow]
      unfold r
      rw [map_div₀]
      rw [div_pow] at eq
      field_simp at eq ⊢
      linear_combination -eq
    obtain ⟨B,hB⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) _).mpr fixed
    exact ⟨B,by rw [hB,div_pow,hr,div_one,pow_right_comm]⟩
  obtain ⟨e,he⟩ := divides m pm
  have he0 : 0 < e := Nat.pos_of_ne_zero fun h => NeZero.ne m (by rw [he,h,mul_zero])
  have fixed : ∀ σ : Gal((AlgebraicClosure K)/K), σ (ζ ^ e) = ζ ^ e := by
    intro σ
    obtain ⟨a,⟨k,hk⟩,ha⟩ := act σ
    rw [map_pow, ← div_eq_one_iff_eq (pow_ne_zero _ hζ0), ← div_pow, ha, hk, pow_mul]
    rw [← pow_mul, ← pow_mul, show d * (k * e) = m * k by rw [he]; ring,
      pow_mul, hζ.pow_eq_one, one_pow]
  obtain ⟨z,hz⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) _).mpr fixed
  have hz' : z ^ d = 1 := by
    apply (algebraMap K (AlgebraicClosure K)).injective
    rw [map_pow,hz,← pow_mul,mul_comm,← he,hζ.pow_eq_one,map_one]
  have hC := congrArg (algebraMap K (AlgebraicClosure K)) (hc z d hd hz')
  rw [map_pow,hz,← pow_mul,map_one, hζ.pow_eq_one_iff_dvd,he,mul_comm d] at hC
  obtain ⟨k,hk⟩ := Nat.dvd_of_mul_dvd_mul_left he0 hC
  exact ⟨A ^ k,by rw [map_pow,pow_right_comm,hA,hk,pow_mul]⟩
end Characters

section Stabilize
open Polynomial Height
variable {K : Type} [Field K] [NumberField K]

lemma cyclo (n a : ℕ) [NeZero n] (ha : Nat.Coprime a n) :
    ∃ σ : Gal((AlgebraicClosure K)/ℚ), ∀ z : (AlgebraicClosure K), z ^ n = 1 → σ z = z ^ a := by
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) n
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) := Algebra.IsAlgebraic.trans ℚ K _
  have : IsAlgClosure ℚ (AlgebraicClosure K) := ⟨inferInstance, inferInstance⟩
  have e : minpoly ℚ ζ = minpoly ℚ (ζ ^ a) := by
    rw [← cyclotomic_eq_minpoly_rat hζ (NeZero.pos _),
      ← cyclotomic_eq_minpoly_rat (hζ.pow_of_coprime a ha) (NeZero.pos _)]
  obtain ⟨σ,hσ⟩ := minpoly.exists_algEquiv_of_root' (x := ζ ^ a)
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) ζ) (by rw [e]; exact minpoly.aeval _ _)
  refine ⟨σ, fun z hz => ?_⟩
  obtain ⟨i,-,rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
  rw [map_pow,hσ,pow_right_comm]

lemma raise_dvd {A : Type} [Monoid A] {n m : ℕ} (h : n ∣ m)
    {x : A} (e : x ^ n = 1) : x ^ m = 1 := by
  obtain ⟨i,rfl⟩ := h
  rw [pow_mul,e,one_pow]

-- Minimize the number of restrictions to K of automorphisms fixing roots of unity.
lemma stabilize (K : Type) [Field K] [NumberField K] :
    ∃ D : ℕ, 0 < D ∧ ∀ (m C : ℕ), 0 < m → 0 < C → D ∣ m → C ∣ m →
      ∀ t : (AlgebraicClosure K), Fixed m t → t ^ (m*C) = 1 → t ^ m = 1 := by
  let T (n : ℕ) : Set (K →ₐ[ℚ] (AlgebraicClosure K)) := {f | ∃ σ : Gal((AlgebraicClosure K)/ℚ),
    (∀ x, σ (algebraMap K (AlgebraicClosure K) x) = f x) ∧ ∀ t : (AlgebraicClosure K), t ^ n = 1 → σ t = t}
  have ex : ∃ r : ℕ, ∃ n : ℕ, 0 < n ∧ (T n).ncard = r := ⟨_,1,by decide,rfl⟩
  obtain ⟨D,hD,hmin⟩ := Nat.find_spec ex
  refine ⟨D,hD,fun m C hm hC hd hc t ht he => ?_⟩
  have hsub : T (m*C) ⊆ T D := by
    rintro f ⟨σ,hσ,h⟩
    exact ⟨σ,hσ,fun z hz => h z (raise_dvd (dvd_mul_of_dvd_left hd C) hz)⟩
  have eq := Set.eq_of_subset_of_ncard_le hsub (by
    rw [hmin]
    exact Nat.find_min' ex ⟨m*C,mul_pos hm hC,rfl⟩)
  have cop : Nat.Coprime (m+1) m := by simp [Nat.coprime_self_add_left]
  have : NeZero (m*C) := ⟨(mul_pos hm hC).ne'⟩
  obtain ⟨σ,hσ⟩ := cyclo (K := K) (m*C) (m+1)
    (cop.mul_right (cop.coprime_dvd_right hc))
  have hfix (z : (AlgebraicClosure K)) (hz : z ^ m = 1) : σ z = z := by
    rw [hσ z (raise_dvd (dvd_mul_right _ _) hz),pow_succ,hz,one_mul]
  let f := σ.toAlgHom.comp (IsScalarTower.toAlgHom ℚ K (AlgebraicClosure K))
  have hf : f ∈ T D := ⟨σ,fun _ => rfl,fun z hz => hfix z (raise_dvd hd hz)⟩
  rw [← eq] at hf
  obtain ⟨τ,hτ,htau⟩ := hf
  let ρ : Gal((AlgebraicClosure K)/K) := AlgEquiv.ofRingEquiv (f := (τ⁻¹ * σ).toRingEquiv)
    (fun x => τ.symm_apply_eq.mpr (hτ x).symm)
  have hρ (z : (AlgebraicClosure K)) (hz : z ^ m = 1) : ρ z = z :=
    τ.symm_apply_eq.mpr ((hfix z hz).trans (htau z (raise_dvd (dvd_mul_right _ _) hz)).symm)
  have hs : σ t = τ t := τ.symm_apply_eq.mp (ht ρ hρ)
  rw [hσ t he,htau t he,pow_succ] at hs
  have ht0 : t ≠ 0 := fun h => zero_ne_one (by
    rw [← he,h,zero_pow (mul_pos hm hC).ne'])
  exact mul_right_cancel₀ ht0 (hs.trans (one_mul _).symm)

def Witness (u v A : K) (C m : ℕ) : Prop :=
  ∃ (b : ℕ) (w : (AlgebraicClosure K)), Fixed m w ∧ w ≠ 0 ∧
    w ^ m = algebraMap K (AlgebraicClosure K) (v / u ^ b) ∧
    (algebraMap K (AlgebraicClosure K) A) ^ m = (w ^ m) ^ C

lemma bounded {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) (hl : Local u v)
    {C : ℕ} (hc : ∀ x : K, ∀ n : ℕ, 0 < n → x ^ n = 1 → x ^ C = 1)
    (m : ℕ) [NeZero m] :
    ∃ A ∈ {a : K | logHeight₁ a ≤ C * (logHeight₁ v + logHeight₁ u)}, Witness u v A C m := by
  obtain ⟨b,hb,w,hf,hw⟩ := kummer hu hv hl m
  have hw0 : w ≠ 0 := fun e => (map_ne_zero_iff _ (algebraMap K (AlgebraicClosure K)).injective).mpr
    (div_ne_zero hv (pow_ne_zero b hu)) (by rw [← hw,e,zero_pow (NeZero.ne _)])
  obtain ⟨A,hA⟩ := sah hw0 hf (fun σ => by rw [hw,σ.commutes]) hc
  refine ⟨A,?_,b,w,hf,hw0,hw,hA⟩
  have eq : A ^ m = (v / u ^ b) ^ C := by
    apply (algebraMap K (AlgebraicClosure K)).injective
    rw [map_pow,map_pow,hA,hw]
  have h := logHeight₁_mul_le v (u ^ b)⁻¹
  rw [← div_eq_mul_inv,logHeight₁_inv,logHeight₁_pow] at h
  have hb' : (b : ℝ) ≤ m := by exact_mod_cast hb.le
  have hm : (1 : ℝ) ≤ m := by
    have hm1 : 1 ≤ m := by
      have := NeZero.pos m
      omega
    exact_mod_cast hm1
  change logHeight₁ A ≤ _
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < m by linarith)
  rw [← logHeight₁_pow,eq,logHeight₁_pow,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg C)
  nlinarith [zero_le_logHeight₁ v, zero_le_logHeight₁ u]

omit [NumberField K] in
lemma compare {u v A : K} {C m l : ℕ} {w : (AlgebraicClosure K)} {a : ℕ}
    (hf : Fixed l w) (hw : w ≠ 0) (he : w ^ l = algebraMap K (AlgebraicClosure K) (v / u ^ a))
    (ha : (algebraMap K (AlgebraicClosure K) A) ^ l = (w ^ l) ^ C)
    (h : Witness u v A C m)
    (stable : ∀ t : (AlgebraicClosure K), Fixed m t → t ^ (m*C) = 1 → t ^ m = 1)
    (r : ℕ) (hr : m = l*r) :
    ∃ b : ℕ, v / u ^ b = (v / u ^ a) ^ r := by
  obtain ⟨b,z,hz,hz0,ez,ea⟩ := h
  have heq : (algebraMap K (AlgebraicClosure K) A) ^ m = (w ^ m) ^ C := by
    rw [hr,pow_mul,ha,pow_right_comm (w ^ l),← pow_mul w]
  have hzw : (z / w) ^ m = 1 := by
    apply stable
    · intro σ hσ
      rw [map_div₀,hz σ hσ,hf σ (fun t ht => hσ t (raise_dvd ⟨r,hr⟩ ht))]
    · rw [div_pow,pow_mul,pow_mul,← ea,← heq,div_self]
      rw [heq]
      exact pow_ne_zero _ (pow_ne_zero _ hw)
  rw [div_pow,div_eq_one_iff_eq (pow_ne_zero _ hw),ez] at hzw
  refine ⟨b,(algebraMap K (AlgebraicClosure K)).injective ?_⟩
  rw [hzw,hr,pow_mul,map_pow,he]

-- The later factorial ratio can be chosen divisible by the earlier ratio minus one.
omit [NumberField K] in
lemma finish_powers {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) (a : ℕ)
    (h : ∀ N : ℕ, 0 < N → ∃ r : ℕ, 1 < r ∧ N ∣ r ∧
      ∃ b : ℕ, v / u ^ b = (v / u ^ a) ^ r) : ∃ n : ℤ, u ^ n = v := by
  have relation (r b : ℕ) (hr : 1 < r) (e : v / u ^ b = (v / u ^ a) ^ r) :
      v ^ (r-1) = u ^ ((↑(a*r) : ℤ) - b) := by
    rw [div_pow,← pow_mul,div_eq_div_iff (pow_ne_zero _ hu) (pow_ne_zero _ hu)] at e
    rw [zpow_sub₀ hu,zpow_natCast,zpow_natCast,eq_div_iff (pow_ne_zero _ hu)]
    apply mul_left_cancel₀ hv
    rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega)]
    exact e.symm
  obtain ⟨r,hr,-,b,he⟩ := h 1 one_pos
  obtain ⟨s,hs,⟨k,hk⟩,c,he'⟩ := h (r-1) (by omega)
  let i : ℤ := (↑(a*r) : ℤ) - b
  let j : ℤ := (↑(a*s) : ℤ) - c
  have e₁ : u ^ (i * k) = v ^ s := by
    rw [zpow_mul,zpow_natCast,← show v ^ (r-1) = u ^ i from relation r b hr he,
      ← pow_mul,hk]
  have e₂ : u ^ j = v ^ (s-1) := (relation s c hs he').symm
  refine ⟨i * k - j, ?_⟩
  rw [zpow_sub₀ hu,e₁,e₂,div_eq_iff (pow_ne_zero _ hv),← pow_succ',
    Nat.sub_add_cancel (by omega)]

lemma schinzel {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) (hl : Local u v) :
    ∃ n : ℤ, u ^ n = v := by
  obtain ⟨C,hC,hc⟩ := torsion_bound K
  obtain ⟨D,hD,hd⟩ := stabilize K
  let S := {a : K | logHeight₁ a ≤ C * (logHeight₁ v + logHeight₁ u)}
  have hS : S.Finite := finite_setOfPred_logHeight₁_le K _
  have freq : ∃ᶠ n : ℕ in atTop, ∃ A ∈ S, Witness u v A C n.factorial := by
    apply Eventually.frequently
    apply Eventually.of_forall
    intro n
    have : NeZero n.factorial := ⟨(Nat.factorial_pos n).ne'⟩
    exact bounded hu hv hl hc _
  obtain ⟨A,-,ha⟩ := (hS.frequently_exists (p := fun A (n : ℕ) => Witness u v A C n.factorial)).mp freq
  obtain ⟨i,a,w,hf,hw,he,he'⟩ := ha.exists
  apply finish_powers hu hv a
  intro N hN
  obtain ⟨j,hj,hj'⟩ := (ha.and_eventually
    (eventually_ge_atTop (2 * N * i.factorial + D + C))).exists
  have hi := Nat.factorial_pos i
  have hdiv := Nat.dvd_factorial (show 0 < 2 * N * i.factorial by positivity)
    (show 2 * N * i.factorial ≤ j by omega)
  obtain ⟨k,hk⟩ := hdiv
  have hk0 : k ≠ 0 := fun e => (Nat.factorial_pos j).ne' (by rw [hk,e,mul_zero])
  let r := 2 * (N * k)
  have hr : j.factorial = i.factorial * r := by rw [hk]; unfold r; ring
  have hpos : 0 < N * k := by positivity
  refine ⟨r,by unfold r; omega,dvd_mul_of_dvd_right (dvd_mul_right N k) 2,?_⟩
  exact compare hf hw he he' hj (hd _ _ (Nat.factorial_pos j) hC
    (Nat.dvd_factorial hD (by omega)) (Nat.dvd_factorial hC (by omega))) r hr
end Stabilize

lemma two_terms {K : Type} [Field K] [NumberField K] (R : Subring K)
    (hden : ∃ N : ℕ, N ≠ 0 ∧ ∀ x ∈ R, ∃ k : ℕ, IsIntegral ℤ ((N : K) ^ k * x))
    (coeff : Fin 2 → R) (base : Fin 2 → Rˣ) (hc : ∀ i, coeff i ≠ 0)
    (hz : HasZeroAtEveryPrime (recurrence coeff base)) :
    ∃ n : ℤ, recurrence coeff base n = 0 := by
  obtain ⟨N,hN,hclear⟩ := hden
  let U := base 0 * (base 1)⁻¹
  let t := -coeff 1
  have norm (n : ℤ) : coeff 0 * (U ^ n).val - t =
      recurrence coeff base n * (((base 1)⁻¹ ^ n).val) := by
    rw [← OMA.R_arxiv_2609_16392_R1.recurrence_mul_unit]
    simp [recurrence,Fin.sum_univ_two,U,t,sub_neg_eq_add]
  have local_eq (P : Ideal R) (hp : P.IsPrime) (hne : P ≠ ⊥) :
      ∃ n : ℤ, coeff 0 * (U ^ n).val - t ∈ P := by
    obtain ⟨n,hn⟩ := hz P hp hne
    exact ⟨n,by rw [norm]; exact P.mul_mem_right _ hn⟩
  have hl := reduce_seq R hN hclear U (coeff 0) t (hc 0) local_eq
  have h0 : (coeff 0 : K) ≠ 0 := fun e => hc 0 (Subtype.ext e)
  have ht : (t : K) ≠ 0 := fun e => (neg_ne_zero.mpr (hc 1)) (Subtype.ext e)
  obtain ⟨n,hn⟩ := schinzel (U.isUnit.map R.subtype).ne_zero (div_ne_zero ht h0) hl
  have he : ((U ^ n).val : K) = (U.val : K) ^ n := by
    have h := Units.val_zpow_eq_zpow_val (Units.map (R.subtype : R →* K) U) n
    rw [← map_zpow] at h
    exact h
  have eq : coeff 0 * (U ^ n).val = t := by
    apply Subtype.ext
    change (coeff 0 : K) * ((U ^ n).val : K) = (t : K)
    change (U.val : K) ^ n = (t : K) / (coeff 0 : K) at hn
    rw [he,hn,mul_div_cancel₀ _ h0]
  refine ⟨n,?_⟩
  have h := norm n
  rw [eq,sub_self] at h
  exact (mul_eq_zero.mp h.symm).resolve_right (Units.ne_zero _)

end ExponentialCongruences
end
end

theorem OMA.solution : OMA.R_arxiv_2609_16392_R1_H1_R1.H1 := by
  intro K _ _ R _ _ hden coeff base hc _ hz
  exact ExponentialCongruences.two_terms R hden coeff base hc hz
