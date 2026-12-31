import OMAReductions.R_Erdos141_erdos_141_R2
import Mathlib

/-!
# Elementary Selberg sieve upper bound for `Erdos141.erdos_141.R2.H2`

For `k ≥ 3` and `j < (k - 1) * k!` with `¬ k! ∣ j`, the `m = k + 1` offsets
`0, k!, 2k!, ..., (k - 1)k!, j` are pairwise distinct and bounded by `M = (k - 1)k! + 1`.
Sieving by squarefree integers `d ≤ z = ⌊X^{1/8}⌋` coprime to `Q = M!` gives constant
residue density `ω(p) = m` for every prime `p ∣ d`, an elementary diagonalization of the
Selberg quadratic form with `|λ_d| ≤ 1`, and an elementary lower bound
`S(z) ≥ (log X / (16 m Q))^m` via the divisor-tuple inequality `#{u : ∏ u = n} ≤ m^{Ω(n)}`.
-/

namespace OMA.P_Erdos141_erdos_141_R2_H2

open Finset BigOperators

/- Part 1: Modular residue counting for a product of `m` shifted linear forms -/

private lemma primeFactors_prod_of_primes {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, p).primeFactors = s := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hpp : p.Prime := hs p (Finset.mem_insert_self p s)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have hprod_ne : (∏ q ∈ s, q) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun q hq => (hs' q hq).ne_zero)
    rw [Finset.prod_insert hp, Nat.primeFactors_mul hpp.ne_zero hprod_ne,
        hpp.primeFactors, ih hs']
    simp

private lemma residue_count_prime {m p : ℕ} (hp : p.Prime) (h : Fin m → ℕ)
    (hinj : Function.Injective (fun r : Fin m => (h r : ZMod p))) :
    ((Finset.range p).filter (fun a => p ∣ ∏ r : Fin m, (a + h r))).card = m := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let f : Fin m → ℕ := fun r => (-(h r : ZMod p)).val
  have hf_mem : ∀ r : Fin m, f r ∈ (Finset.range p).filter (fun a => p ∣ ∏ s : Fin m, (a + h s)) := by
    intro r
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨ZMod.val_lt _, ?_⟩
    have hdvd : p ∣ f r + h r := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      simp [f]
    exact dvd_trans hdvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ r))
  have hf_inj : Function.Injective f := by
    intro r₁ r₂ heq
    have hz : (-(h r₁ : ZMod p)) = -(h r₂ : ZMod p) := by
      rw [← ZMod.natCast_zmod_val (-(h r₁ : ZMod p)), ← ZMod.natCast_zmod_val (-(h r₂ : ZMod p))]
      exact congrArg (Nat.cast : ℕ → ZMod p) heq
    exact hinj (neg_inj.mp hz)
  have hset : (Finset.range p).filter (fun a => p ∣ ∏ s : Fin m, (a + h s)) =
      Finset.univ.image f := by
    ext a
    constructor
    · intro ha
      rw [Finset.mem_filter, Finset.mem_range] at ha
      have h0 : ((∏ s : Fin m, (a + h s) : ℕ) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr ha.2
      rw [Nat.cast_prod, Finset.prod_eq_zero_iff] at h0
      obtain ⟨r, -, hr⟩ := h0
      rw [Nat.cast_add] at hr
      have ha_eq : (a : ZMod p) = -(h r : ZMod p) := eq_neg_of_add_eq_zero_left hr
      rw [Finset.mem_image]
      refine ⟨r, Finset.mem_univ _, ?_⟩
      dsimp [f]
      rw [← ha_eq, ZMod.val_natCast, Nat.mod_eq_of_lt ha.1]
    · intro ha
      rw [Finset.mem_image] at ha
      obtain ⟨r, -, rfl⟩ := ha
      exact hf_mem r
  rw [hset, Finset.card_image_of_injective _ hf_inj, Finset.card_fin]

private lemma residue_count_mul {d₁ d₂ : ℕ} (hcop : Nat.Coprime d₁ d₂)
    (P : ℕ → ℕ)
    (hmod₁ : ∀ a b, a % d₁ = b % d₁ → (d₁ ∣ P a ↔ d₁ ∣ P b))
    (hmod₂ : ∀ a b, a % d₂ = b % d₂ → (d₂ ∣ P a ↔ d₂ ∣ P b)) :
    ((Finset.range (d₁ * d₂)).filter (fun a => d₁ * d₂ ∣ P a)).card =
      ((Finset.range d₁).filter (fun a => d₁ ∣ P a)).card *
      ((Finset.range d₂).filter (fun a => d₂ ∣ P a)).card := by
  classical
  by_cases hd₁ : d₁ = 0
  · subst hd₁; simp
  by_cases hd₂ : d₂ = 0
  · subst hd₂; simp
  have : NeZero d₁ := ⟨hd₁⟩
  have : NeZero d₂ := ⟨hd₂⟩
  have : NeZero (d₁ * d₂) := ⟨mul_ne_zero hd₁ hd₂⟩
  let e : ZMod (d₁ * d₂) ≃+* ZMod d₁ × ZMod d₂ := ZMod.chineseRemainder hcop
  let S := (Finset.range (d₁ * d₂)).filter (fun a => d₁ * d₂ ∣ P a)
  let S₁ := (Finset.range d₁).filter (fun a => d₁ ∣ P a)
  let S₂ := (Finset.range d₂).filter (fun a => d₂ ∣ P a)
  have hbij : S.card = (S₁ ×ˢ S₂).card := by
    refine Finset.card_bij (fun a _ => (a % d₁, a % d₂)) ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter] at ha
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter,
        Finset.mem_range, Finset.mem_range]
      refine ⟨⟨Nat.mod_lt _ (Nat.pos_of_ne_zero hd₁), ?_⟩,
        ⟨Nat.mod_lt _ (Nat.pos_of_ne_zero hd₂), ?_⟩⟩
      · exact (hmod₁ (a % d₁) a (Nat.mod_mod a d₁)).mpr (dvd_trans (dvd_mul_right d₁ d₂) ha.2)
      · exact (hmod₂ (a % d₂) a (Nat.mod_mod a d₂)).mpr (dvd_trans (dvd_mul_left d₂ d₁) ha.2)
    · intro a ha b hb heq
      rw [Finset.mem_filter, Finset.mem_range] at ha hb
      have h1 : a % d₁ = b % d₁ := congrArg Prod.fst heq
      have h2 : a % d₂ = b % d₂ := congrArg Prod.snd heq
      have hz1 : (a : ZMod d₁) = (b : ZMod d₁) := (ZMod.natCast_eq_natCast_iff' a b d₁).mpr h1
      have hz2 : (a : ZMod d₂) = (b : ZMod d₂) := (ZMod.natCast_eq_natCast_iff' a b d₂).mpr h2
      have hze : e (a : ZMod (d₁ * d₂)) = e (b : ZMod (d₁ * d₂)) := by
        ext
        · simpa [e, ZMod.chineseRemainder] using hz1
        · simpa [e, ZMod.chineseRemainder] using hz2
      have hz : (a : ZMod (d₁ * d₂)) = (b : ZMod (d₁ * d₂)) := e.injective hze
      have hmod_ab := (ZMod.natCast_eq_natCast_iff' a b (d₁ * d₂)).mp hz
      rw [Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt hb.1] at hmod_ab
      exact hmod_ab
    · intro p hp
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter,
        Finset.mem_range, Finset.mem_range] at hp
      let z : ZMod (d₁ * d₂) := e.symm ((p.1 : ZMod d₁), (p.2 : ZMod d₂))
      refine ⟨z.val, ?_, ?_⟩
      · have hz1 : (z.val : ZMod d₁) = (p.1 : ZMod d₁) := by
          have := congrArg Prod.fst (e.apply_symm_apply ((p.1 : ZMod d₁), (p.2 : ZMod d₂)))
          simpa [z, e, ZMod.chineseRemainder] using this
        have hz2 : (z.val : ZMod d₂) = (p.2 : ZMod d₂) := by
          have := congrArg Prod.snd (e.apply_symm_apply ((p.1 : ZMod d₁), (p.2 : ZMod d₂)))
          simpa [z, e, ZMod.chineseRemainder] using this
        have hm1 : z.val % d₁ = p.1 % d₁ := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hz1
        have hm2 : z.val % d₂ = p.2 % d₂ := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hz2
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨ZMod.val_lt z, hcop.mul_dvd_of_dvd_of_dvd ?_ ?_⟩
        · exact (hmod₁ _ _ hm1).mpr hp.1.2
        · exact (hmod₂ _ _ hm2).mpr hp.2.2
      · have hz1 : (z.val : ZMod d₁) = (p.1 : ZMod d₁) := by
          have := congrArg Prod.fst (e.apply_symm_apply ((p.1 : ZMod d₁), (p.2 : ZMod d₂)))
          simpa [z, e, ZMod.chineseRemainder] using this
        have hz2 : (z.val : ZMod d₂) = (p.2 : ZMod d₂) := by
          have := congrArg Prod.snd (e.apply_symm_apply ((p.1 : ZMod d₁), (p.2 : ZMod d₂)))
          simpa [z, e, ZMod.chineseRemainder] using this
        have hm1 : z.val % d₁ = p.1 % d₁ := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hz1
        have hm2 : z.val % d₂ = p.2 % d₂ := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hz2
        rw [Nat.mod_eq_of_lt hp.1.1] at hm1
        rw [Nat.mod_eq_of_lt hp.2.1] at hm2
        exact Prod.ext hm1 hm2
  rw [hbij, Finset.card_product]

private lemma prod_shift_dvd_mod {m d a b : ℕ} (h : Fin m → ℕ) (hmod : a % d = b % d) :
    (d ∣ ∏ r : Fin m, (a + h r)) ↔ (d ∣ ∏ r : Fin m, (b + h r)) := by
  have hcast : ∀ x : ℕ, (d ∣ ∏ r : Fin m, (x + h r)) ↔
      ((∏ r : Fin m, (x + h r) : ℕ) : ZMod d) = 0 := fun x =>
    (ZMod.natCast_eq_zero_iff _ _).symm
  rw [hcast a, hcast b]
  have hab : (a : ZMod d) = (b : ZMod d) := (ZMod.natCast_eq_natCast_iff' a b d).mpr hmod
  simp only [Nat.cast_prod, Nat.cast_add, hab]

private lemma residue_count_squarefree {m M : ℕ} (h : Fin m → ℕ)
    (hdist : Function.Injective h) (hbound : ∀ r, h r < M) :
    ∀ d : ℕ, Squarefree d → d.Coprime M.factorial →
      ((Finset.range d).filter (fun a => d ∣ ∏ r : Fin m, (a + h r))).card =
        m ^ d.primeFactors.card := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hsq hcop
    by_cases hd1 : d = 1
    · subst hd1; simp
    · let p := d.minFac
      have hp : p.Prime := Nat.minFac_prime hd1
      have hpd : p ∣ d := Nat.minFac_dvd d
      obtain ⟨d', hd'⟩ := hpd
      have hcop_pd' : Nat.Coprime p d' := by
        rw [hp.coprime_iff_not_dvd]
        intro hdiv
        have hpp : p * p ∣ d := by rw [hd']; exact mul_dvd_mul_left p hdiv
        exact hp.ne_one (isUnit_iff_eq_one.mp (hsq p hpp))
      have hsq' : Squarefree d' := hsq.squarefree_of_dvd ⟨p, by rw [hd', mul_comm]⟩
      have hcop' : d'.Coprime M.factorial := hcop.coprime_dvd_left ⟨p, by rw [hd', mul_comm]⟩
      have hcop_p : p.Coprime M.factorial := hcop.coprime_dvd_left ⟨d', hd'⟩
      have hp_gt : M < p := by
        by_contra hle
        push Not at hle
        have hdvdM : p ∣ M.factorial := Nat.dvd_factorial hp.pos hle
        have := Nat.dvd_gcd (dvd_refl p) hdvdM
        rw [hcop_p.gcd_eq_one] at this
        exact hp.ne_one (Nat.dvd_one.mp this)
      have hinj_p : Function.Injective (fun r : Fin m => (h r : ZMod p)) := by
        intro r₁ r₂ heq
        have hm := (ZMod.natCast_eq_natCast_iff' (h r₁) (h r₂) p).mp heq
        rw [Nat.mod_eq_of_lt ((hbound r₁).trans hp_gt),
            Nat.mod_eq_of_lt ((hbound r₂).trans hp_gt)] at hm
        exact hdist hm
      have hd'_lt : d' < d := by
        have hp2 := hp.two_le
        have hd'_pos : 0 < d' := Nat.pos_of_ne_zero hsq'.ne_zero
        nlinarith
      rw [hd']
      rw [residue_count_mul hcop_pd' (fun a => ∏ r : Fin m, (a + h r))
        (fun a b hab => prod_shift_dvd_mod h hab)
        (fun a b hab => prod_shift_dvd_mod h hab)]
      rw [residue_count_prime hp h hinj_p, ih d' hd'_lt hsq' hcop']
      have hpf : (p * d').primeFactors = insert p d'.primeFactors := by
        rw [Nat.primeFactors_mul hp.ne_zero hsq'.ne_zero, hp.primeFactors]
        simp
      have hp_not_mem : p ∉ d'.primeFactors := by
        rw [Nat.mem_primeFactors]
        intro ⟨_, hdiv, _⟩
        exact hp.coprime_iff_not_dvd.mp hcop_pd' hdiv
      rw [hpf, Finset.card_insert_of_notMem hp_not_mem, pow_succ']

private lemma count_range_approx {d X : ℕ} (hd : 0 < d) (P : ℕ → ℕ)
    (hmod : ∀ a b, a % d = b % d → (d ∣ P a ↔ d ∣ P b)) :
    let w := ((Finset.range d).filter (fun a => d ∣ P a)).card
    |(((Finset.range X).filter (fun a => d ∣ P a)).card : ℝ) -
        (X : ℝ) * ((w : ℝ) / (d : ℝ))| ≤ (w : ℝ) := by
  classical
  intro w
  let q := X / d
  let r := X % d
  have hX : X = q * d + r := (Nat.div_add_mod' X d).symm
  have hr : r < d := Nat.mod_lt X hd
  have hmain : ((Finset.range (q * d)).filter (fun a => d ∣ P a)).card = q * w := by
    induction q with
    | zero => simp
    | succ q' ih =>
      have hsplit : Finset.range ((q' + 1) * d) =
          Finset.range (q' * d) ∪ (Finset.range d).image (fun t => q' * d + t) := by
        ext x
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
        constructor
        · intro hx
          by_cases hlt : x < q' * d
          · exact Or.inl hlt
          · right
            have : (q' + 1) * d = q' * d + d := by ring
            exact ⟨x - q' * d, by omega, by omega⟩
        · rintro (hlt | ⟨t, ht, rfl⟩)
          · have : q' * d ≤ (q' + 1) * d := Nat.mul_le_mul_right d (Nat.le_succ q')
            omega
          · have : (q' + 1) * d = q' * d + d := by ring
            omega
      have hdisj : Disjoint (Finset.range (q' * d))
          ((Finset.range d).image (fun t => q' * d + t)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_range] at hx1
        rw [Finset.mem_image] at hx2
        obtain ⟨t, _, rfl⟩ := hx2
        omega
      rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
        (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), ih]
      have hblock : (((Finset.range d).image (fun t => q' * d + t)).filter
          (fun a => d ∣ P a)).card = w := by
        refine Finset.card_bij (fun a _ => a - q' * d) ?_ ?_ ?_
        · intro a ha
          rw [Finset.mem_filter, Finset.mem_image] at ha
          obtain ⟨⟨t, ht, rfl⟩, hdvd⟩ := ha
          rw [Finset.mem_filter]
          refine ⟨by simpa using ht, ?_⟩
          have hmt : (q' * d + t - q' * d) % d = (q' * d + t) % d := by
            simp [Nat.mul_add_mod_self_right]
          exact (hmod _ _ hmt).mpr hdvd
        · intro a ha b hb heq
          rw [Finset.mem_filter, Finset.mem_image] at ha hb
          obtain ⟨⟨t₁, _, rfl⟩, _⟩ := ha
          obtain ⟨⟨t₂, _, rfl⟩, _⟩ := hb
          omega
        · intro t ht
          rw [Finset.mem_filter] at ht
          refine ⟨q' * d + t, ?_, by omega⟩
          rw [Finset.mem_filter, Finset.mem_image]
          refine ⟨⟨t, ht.1, rfl⟩, ?_⟩
          have hmt : (q' * d + t) % d = t % d := by simp [Nat.mul_add_mod_self_right]
          exact (hmod _ _ hmt).mpr ht.2
      rw [hblock]
      ring
  have hsplitX : Finset.range X =
      Finset.range (q * d) ∪ (Finset.range r).image (fun t => q * d + t) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
    constructor
    · intro hx
      by_cases hlt : x < q * d
      · exact Or.inl hlt
      · right; exact ⟨x - q * d, by omega, by omega⟩
    · rintro (hlt | ⟨t, ht, rfl⟩) <;> omega
  have hdisjX : Disjoint (Finset.range (q * d))
      ((Finset.range r).image (fun t => q * d + t)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_range] at hx1
    rw [Finset.mem_image] at hx2
    obtain ⟨t, _, rfl⟩ := hx2
    omega
  rw [hsplitX, Finset.filter_union, Finset.card_union_of_disjoint
    (hdisjX.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), hmain]
  let rem := (((Finset.range r).image (fun t => q * d + t)).filter (fun a => d ∣ P a)).card
  have hrem_le : rem ≤ w := by
    refine Finset.card_le_card_of_injOn (fun a => a - q * d) ?_ ?_
    · intro a ha
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_image] at ha
      obtain ⟨⟨t, ht, rfl⟩, hdvd⟩ := ha
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      dsimp only
      refine ⟨by rw [Finset.mem_range] at ht; omega, ?_⟩
      have hmt : (q * d + t - q * d) % d = (q * d + t) % d := by
        simp [Nat.mul_add_mod_self_right]
      exact (hmod _ _ hmt).mpr hdvd
    · intro a ha b hb heq
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_image] at ha hb
      obtain ⟨⟨t₁, _, rfl⟩, _⟩ := ha
      obtain ⟨⟨t₂, _, rfl⟩, _⟩ := hb
      dsimp only at heq
      omega
  have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hX_R : (X : ℝ) = (q : ℝ) * (d : ℝ) + (r : ℝ) := by exact_mod_cast hX
  have hr_leR : (r : ℝ) ≤ (d : ℝ) := by exact_mod_cast hr.le
  have hrem_leR : (rem : ℝ) ≤ (w : ℝ) := by exact_mod_cast hrem_le
  have hcalc : ((q * w + rem : ℕ) : ℝ) - (X : ℝ) * ((w : ℝ) / (d : ℝ)) =
      (rem : ℝ) - ((r : ℝ) / (d : ℝ)) * (w : ℝ) := by
    push_cast
    rw [hX_R]
    field_simp [hd_posR.ne']
    ring
  change |((q * w + rem : ℕ) : ℝ) - (X : ℝ) * ((w : ℝ) / (d : ℝ))| ≤ (w : ℝ)
  rw [hcalc, abs_le]
  have hfrac_nonneg : 0 ≤ (r : ℝ) / (d : ℝ) := div_nonneg (Nat.cast_nonneg r) hd_posR.le
  have hfrac_le : (r : ℝ) / (d : ℝ) ≤ 1 := (div_le_one hd_posR).mpr hr_leR
  have hw_nonneg : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
  have hrem_nonneg : (0 : ℝ) ≤ (rem : ℝ) := Nat.cast_nonneg rem
  constructor <;> nlinarith

/- Part 2: Multiplicative Selberg weights on squarefree integers -/

private lemma prod_primeFactors_eq_of_squarefree {d : ℕ} (hsq : Squarefree d) :
    ∏ p ∈ d.primeFactors, p = d :=
  Nat.prod_primeFactors_of_squarefree hsq

private lemma squarefree_div {a d : ℕ} (hd : Squarefree d) (had : a ∣ d) :
    Squarefree (d / a) :=
  hd.squarefree_of_dvd (Nat.div_dvd_of_dvd had)

private lemma coprime_div_of_squarefree {a d : ℕ} (hd : Squarefree d) (had : a ∣ d) :
    Nat.Coprime a (d / a) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  let p := (Nat.gcd a (d / a)).minFac
  have hp : p.Prime := Nat.minFac_prime hne
  have hpg : p ∣ Nat.gcd a (d / a) := Nat.minFac_dvd _
  have hpa : p ∣ a := dvd_trans hpg (Nat.gcd_dvd_left _ _)
  have hpda : p ∣ d / a := dvd_trans hpg (Nat.gcd_dvd_right _ _)
  have hpp : p * p ∣ d := by
    rw [← Nat.mul_div_cancel' had]
    exact mul_dvd_mul hpa hpda
  exact hp.ne_one (isUnit_iff_eq_one.mp (hd p hpp))

private lemma primeFactors_mul_disjoint {a b : ℕ} (hcop : Nat.Coprime a b) :
    Disjoint a.primeFactors b.primeFactors := by
  rw [Finset.disjoint_left]
  intro p hpa hpb
  have hpa' := Nat.dvd_of_mem_primeFactors hpa
  have hpb' := Nat.dvd_of_mem_primeFactors hpb
  have hpg := Nat.dvd_gcd hpa' hpb'
  rw [hcop.gcd_eq_one] at hpg
  exact (Nat.prime_of_mem_primeFactors hpa).ne_one (Nat.dvd_one.mp hpg)

private lemma primeFactors_lcm {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Nat.lcm a b).primeFactors = a.primeFactors ∪ b.primeFactors := by
  ext p
  simp only [Nat.mem_primeFactors, Finset.mem_union, ne_eq]
  have hlcm : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha hb
  constructor
  · rintro ⟨hp, hdvd, _⟩
    have hmul : p ∣ a * b := dvd_trans hdvd (Nat.lcm_dvd (dvd_mul_right a b) (dvd_mul_left b a))
    rcases hp.dvd_mul.mp hmul with h1 | h2
    · exact Or.inl ⟨hp, h1, ha⟩
    · exact Or.inr ⟨hp, h2, hb⟩
  · rintro (⟨hp, h1, _⟩ | ⟨hp, h2, _⟩)
    · exact ⟨hp, dvd_trans h1 (Nat.dvd_lcm_left a b), hlcm⟩
    · exact ⟨hp, dvd_trans h2 (Nat.dvd_lcm_right a b), hlcm⟩

private lemma primeFactors_gcd {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Nat.gcd a b).primeFactors = a.primeFactors ∩ b.primeFactors := by
  ext p
  simp only [Nat.mem_primeFactors, Finset.mem_inter, ne_eq]
  have hgcd : Nat.gcd a b ≠ 0 := Nat.gcd_ne_zero_left ha
  constructor
  · rintro ⟨hp, hdvd, _⟩
    exact ⟨⟨hp, dvd_trans hdvd (Nat.gcd_dvd_left a b), ha⟩,
           ⟨hp, dvd_trans hdvd (Nat.gcd_dvd_right a b), hb⟩⟩
  · rintro ⟨⟨hp, h1, _⟩, ⟨_, h2, _⟩⟩
    exact ⟨hp, Nat.dvd_gcd h1 h2, hgcd⟩

private lemma squarefree_lcm {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    Squarefree (Nat.lcm a b) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hfac : (Nat.lcm a b).factorization p = max (a.factorization p) (b.factorization p) :=
    Nat.factorization_lcm ha.ne_zero hb.ne_zero ▸ rfl
  have hge2 : 2 ≤ (Nat.lcm a b).factorization p := by
    rw [← pow_two] at hpp
    exact (hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero ha.ne_zero hb.ne_zero)).mp hpp
  rw [hfac] at hge2
  rcases le_max_iff.mp hge2 with ha2 | hb2
  · have := (hp.pow_dvd_iff_le_factorization ha.ne_zero).mpr ha2
    rw [pow_two] at this
    exact hp.ne_one (isUnit_iff_eq_one.mp (ha p this))
  · have := (hp.pow_dvd_iff_le_factorization hb.ne_zero).mpr hb2
    rw [pow_two] at this
    exact hp.ne_one (isUnit_iff_eq_one.mp (hb p this))

private lemma sum_neg_one_pow_subsets {α : Type*} [DecidableEq α] (s : Finset α) :
    ∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card = if s = ∅ then 1 else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image (by
        intro a ha b hb heq
        have hax : x ∉ a := fun h => hx (Finset.mem_powerset.mp ha h)
        have hbx : x ∉ b := fun h => hx (Finset.mem_powerset.mp hb h)
        have := congrArg (fun u => u.erase x) heq
        simpa [Finset.erase_insert hax, Finset.erase_insert hbx] using this)]
      have hcard : ∀ t ∈ s.powerset, (-1 : ℝ) ^ (insert x t).card = -((-1 : ℝ) ^ t.card) := by
        intro t ht
        have htx : x ∉ t := fun h => hx (Finset.mem_powerset.mp ht h)
        rw [Finset.card_insert_of_notMem htx, pow_succ]
        ring
      rw [Finset.sum_congr rfl hcard, Finset.sum_neg_distrib, add_neg_cancel]
      simp [Finset.insert_ne_empty]
    · rw [Finset.disjoint_left]
      intro a ha1 ha2
      rw [Finset.mem_image] at ha2
      obtain ⟨b, _, rfl⟩ := ha2
      exact hx (Finset.mem_powerset.mp ha1 (Finset.mem_insert_self x b))

private lemma selberg_mobius_expand {m : ℕ} (hm : 0 < m) (d : ℕ) (hsq : Squarefree d) :
    (d : ℝ) / ((m : ℝ) ^ d.primeFactors.card) =
      ∑ r ∈ d.divisors, ∏ p ∈ r.primeFactors, (((p : ℝ) - (m : ℝ)) / (m : ℝ)) := by
  have hprod : (d : ℝ) / ((m : ℝ) ^ d.primeFactors.card) =
      ∏ p ∈ d.primeFactors, ((p : ℝ) / (m : ℝ)) := by
    rw [Finset.prod_div_distrib, Finset.prod_const]
    have hd_prod : (∏ p ∈ d.primeFactors, (p : ℝ)) = (d : ℝ) := by
      rw [← Nat.cast_prod, prod_primeFactors_eq_of_squarefree hsq]
    rw [hd_prod]
  rw [hprod]
  have h1 : ∀ p ∈ d.primeFactors, (p : ℝ) / (m : ℝ) = 1 + ((p : ℝ) - (m : ℝ)) / (m : ℝ) := by
    intro p _
    have hm0 : (m : ℝ) ≠ 0 := by positivity
    field_simp [hm0]
    ring
  rw [Finset.prod_congr rfl h1, Finset.prod_one_add]
  refine Finset.sum_bij (fun s _ => ∏ p ∈ s, p) ?_ ?_ ?_ ?_
  · intro s hs
    rw [Nat.mem_divisors]
    refine ⟨?_, hsq.ne_zero⟩
    rw [← prod_primeFactors_eq_of_squarefree hsq]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.mem_powerset.mp hs)
  · intro s₁ hs₁ s₂ hs₂ heq
    have hp1 : (∏ p ∈ s₁, p).primeFactors = s₁ :=
      primeFactors_prod_of_primes (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hs₁ hp))
    have hp2 : (∏ p ∈ s₂, p).primeFactors = s₂ :=
      primeFactors_prod_of_primes (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hs₂ hp))
    rw [← hp1, ← hp2, heq]
  · intro r hr
    rw [Nat.mem_divisors] at hr
    have hsq_r : Squarefree r := hsq.squarefree_of_dvd hr.1
    refine ⟨r.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hr.1 hr.2),
      prod_primeFactors_eq_of_squarefree hsq_r⟩
  · intro s hs
    have hps : (∏ p ∈ s, p).primeFactors = s :=
      primeFactors_prod_of_primes (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hs hp))
    rw [hps]

/- Part 3: Divisor-tuple bound `#{u : Fin m → ℕ | ∏ u = n} ≤ m ^ Ω(n)` -/

private def bigOmega (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, n.factorization p

private lemma bigOmega_one : bigOmega 1 = 0 := by simp [bigOmega]

private lemma bigOmega_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    bigOmega (a * b) = bigOmega a + bigOmega b := by
  unfold bigOmega
  rw [Nat.factorization_mul ha hb]
  have hsub1 : a.primeFactors ⊆ (a * b).primeFactors :=
    Nat.primeFactors_mono (dvd_mul_right a b) (mul_ne_zero ha hb)
  have hsub2 : b.primeFactors ⊆ (a * b).primeFactors :=
    Nat.primeFactors_mono (dvd_mul_left b a) (mul_ne_zero ha hb)
  have h1 : ∑ p ∈ (a * b).primeFactors, a.factorization p = ∑ p ∈ a.primeFactors, a.factorization p := by
    symm
    apply Finset.sum_subset hsub1
    intro p hp hpa
    exact Nat.factorization_eq_zero_of_not_dvd (fun hdvd =>
      hpa (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hdvd, ha⟩))
  have h2 : ∑ p ∈ (a * b).primeFactors, b.factorization p = ∑ p ∈ b.primeFactors, b.factorization p := by
    symm
    apply Finset.sum_subset hsub2
    intro p hp hpb
    exact Nat.factorization_eq_zero_of_not_dvd (fun hdvd =>
      hpb (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hdvd, hb⟩))
  simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib, h1, h2]

private lemma bigOmega_prime {p : ℕ} (hp : p.Prime) : bigOmega p = 1 := by
  unfold bigOmega
  rw [hp.primeFactors, Finset.sum_singleton, hp.factorization_self]

private lemma card_prod_tuples_le (m : ℕ) :
    ∀ n : ℕ, 1 ≤ n →
      ∀ S : Finset (Fin m → ℕ), (∀ u ∈ S, ∏ r : Fin m, u r = n) →
        S.card ≤ m ^ bigOmega n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn S hS
    by_cases hn1 : n = 1
    · subst hn1
      rw [bigOmega_one, pow_zero]
      have hsub : S ⊆ {fun _ => 1} := by
        intro u hu
        rw [Finset.mem_singleton]
        funext r
        have hp := hS u hu
        have hdvd : u r ∣ 1 := by
          rw [← hp]
          exact Finset.dvd_prod_of_mem u (Finset.mem_univ r)
        exact Nat.dvd_one.mp hdvd
      exact (Finset.card_le_card hsub).trans (by simp)
    · let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      have hpn : p ∣ n := Nat.minFac_dvd n
      obtain ⟨n', hn'⟩ := hpn
      have hn'_pos : 1 ≤ n' := by
        rcases eq_or_ne n' 0 with rfl | hne <;> omega
      have hn'_lt : n' < n := by
        have := hp.two_le
        nlinarith
      have hchoose : ∀ u ∈ S, ∃ r₀ : Fin m, p ∣ u r₀ := by
        intro u hu
        have hprod : p ∣ ∏ r : Fin m, u r := by rw [hS u hu]; exact ⟨n', hn'⟩
        exact (hp.prime.dvd_finsetProd_iff _).mp hprod |>.imp fun r ⟨_, h⟩ => h
      let S_of (r₀ : Fin m) : Finset (Fin m → ℕ) :=
        (S.filter (fun u => p ∣ u r₀)).image (fun u r => if r = r₀ then u r / p else u r)
      have hcover : S ⊆ Finset.univ.biUnion (fun r₀ : Fin m =>
          (S_of r₀).image (fun u' r => if r = r₀ then p * u' r else u' r)) := by
        intro u hu
        obtain ⟨r₀, hr₀⟩ := hchoose u hu
        rw [Finset.mem_biUnion]
        refine ⟨r₀, Finset.mem_univ _, Finset.mem_image.mpr ?_⟩
        refine ⟨fun r => if r = r₀ then u r / p else u r,
          Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hr₀⟩, rfl⟩, ?_⟩
        funext r
        by_cases hrr : r = r₀
        · subst hrr; simp [Nat.mul_div_cancel' hr₀]
        · simp [hrr]
      have hle_sum : S.card ≤ ∑ r₀ : Fin m, (S_of r₀).card := by
        calc S.card
            ≤ (Finset.univ.biUnion (fun r₀ : Fin m =>
                (S_of r₀).image (fun u' r => if r = r₀ then p * u' r else u' r))).card :=
              Finset.card_le_card hcover
          _ ≤ ∑ r₀ : Fin m, ((S_of r₀).image
                (fun u' r => if r = r₀ then p * u' r else u' r)).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ r₀ : Fin m, (S_of r₀).card :=
              Finset.sum_le_sum (fun r₀ _ => Finset.card_image_le)
      have hprod_S_of : ∀ r₀ : Fin m, ∀ u' ∈ S_of r₀, ∏ r : Fin m, u' r = n' := by
        intro r₀ u' hu'
        rw [Finset.mem_image] at hu'
        obtain ⟨u, hu, rfl⟩ := hu'
        rw [Finset.mem_filter] at hu
        have hmul : p * (∏ r : Fin m, (if r = r₀ then u r / p else u r)) = ∏ r : Fin m, u r := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀),
              ← Finset.mul_prod_erase Finset.univ u (Finset.mem_univ r₀)]
          simp only [↓reduceIte]
          rw [← mul_assoc, Nat.mul_div_cancel' hu.2]
          congr 1
          apply Finset.prod_congr rfl
          intro r hr
          simp [(Finset.mem_erase.mp hr).1]
        rw [hS u hu.1, hn'] at hmul
        exact Nat.eq_of_mul_eq_mul_left hp.pos hmul
      have hbound_each : ∀ r₀ : Fin m, (S_of r₀).card ≤ m ^ bigOmega n' :=
        fun r₀ => ih n' hn'_lt hn'_pos (S_of r₀) (hprod_S_of r₀)
      have hbo : bigOmega n = bigOmega n' + 1 := by
        rw [hn', bigOmega_mul hp.ne_zero (by omega), bigOmega_prime hp, add_comm]
      calc S.card
          ≤ ∑ _r₀ : Fin m, m ^ bigOmega n' := hle_sum.trans (Finset.sum_le_sum fun r₀ _ => hbound_each r₀)
        _ = m * m ^ bigOmega n' := by simp
        _ = m ^ bigOmega n := by rw [hbo, pow_succ']

/- Part 4: Elementary lower bound on the Selberg denominator `S(z)` -/

private lemma geom_tail_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ e ∈ Finset.Icc 1 N, r ^ e ≤ r / (1 - r) := by
  have h1 : ∑ e ∈ Finset.Icc 1 N, r ^ e = r * ∑ i ∈ Finset.range N, r ^ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun e _ => e - 1) ?_ ?_ ?_ ?_
    · intro e he; rw [Finset.mem_Icc] at he; rw [Finset.mem_range]; omega
    · intro a ha b hb heq; rw [Finset.mem_Icc] at ha hb; omega
    · intro i hi; rw [Finset.mem_range] at hi; exact ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro e he; rw [Finset.mem_Icc] at he
      conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ']
  rw [h1, geom_sum_eq hr1.ne]
  have hden : 0 < 1 - r := by linarith
  have hnum : (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) := by
    rw [show r ^ N - 1 = -(1 - r ^ N) by ring, show r - 1 = -(1 - r) by ring, neg_div_neg_eq]
  rw [hnum, mul_div_assoc']
  apply div_le_div_of_nonneg_right _ hden.le
  have hrN : 0 ≤ r ^ N := pow_nonneg hr0 N
  nlinarith

private lemma harmonic_ge_log (L : ℕ) :
    Real.log ((L : ℝ) + 1) ≤ ∑ q ∈ Finset.range L, (1 : ℝ) / ((q : ℝ) + 1) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ]
    have hpos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
    have hstep : Real.log (((L + 1 : ℕ) : ℝ) + 1) - Real.log ((L : ℝ) + 1) ≤
        1 / ((L : ℝ) + 1) := by
      have hdiv : (((L + 1 : ℕ) : ℝ) + 1) / ((L : ℝ) + 1) = 1 + 1 / ((L : ℝ) + 1) := by
        push_cast
        field_simp [hpos.ne']
      have hlog : Real.log (((L + 1 : ℕ) : ℝ) + 1) - Real.log ((L : ℝ) + 1) =
          Real.log (1 + 1 / ((L : ℝ) + 1)) := by
        rw [← Real.log_div (by positivity) hpos.ne', hdiv]
      rw [hlog]
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / ((L : ℝ) + 1) by positivity)
      linarith
    linarith

private lemma coprime_harmonic_lower {y Q : ℕ} (hQ : 0 < Q) :
    Real.log (((y / Q : ℕ) : ℝ) + 1) / (Q : ℝ) ≤
      ∑ t ∈ (Finset.Icc 1 y).filter (fun t => t.Coprime Q), (1 : ℝ) / (t : ℝ) := by
  let L := y / Q
  have hsub : (Finset.range L).image (fun q => q * Q + 1) ⊆
      (Finset.Icc 1 y).filter (fun t => t.Coprime Q) := by
    intro t ht
    rw [Finset.mem_image] at ht
    obtain ⟨q, hq, rfl⟩ := ht
    rw [Finset.mem_range] at hq
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, ?_⟩, ?_⟩
    · have h1 : (q + 1) * Q ≤ L * Q := Nat.mul_le_mul_right Q hq
      have h2 : L * Q ≤ y := Nat.div_mul_le_self y Q
      have h3 : q * Q + 1 ≤ (q + 1) * Q := by nlinarith
      omega
    · simp
  have hle1 : ∑ t ∈ (Finset.range L).image (fun q => q * Q + 1), (1 : ℝ) / (t : ℝ) ≤
      ∑ t ∈ (Finset.Icc 1 y).filter (fun t => t.Coprime Q), (1 : ℝ) / (t : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hinj : Function.Injective (fun q : ℕ => q * Q + 1) := by
    intro q₁ q₂ heq
    dsimp only at heq
    have : q₁ * Q = q₂ * Q := by omega
    exact Nat.eq_of_mul_eq_mul_right hQ this
  rw [Finset.sum_image (fun a _ b _ h => hinj h)] at hle1
  have hle2 : (∑ q ∈ Finset.range L, (1 : ℝ) / ((q : ℝ) + 1)) / (Q : ℝ) ≤
      ∑ q ∈ Finset.range L, (1 : ℝ) / ((q * Q + 1 : ℕ) : ℝ) := by
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro q _
    have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
    rw [div_div]
    apply one_div_le_one_div_of_le (by positivity)
    push_cast
    have h1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
    nlinarith
  have hlog := harmonic_ge_log L
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  exact (div_le_div_of_nonneg_right hlog hQpos.le).trans (hle2.trans hle1)

private lemma rad_fiber_sum_le {m z d : ℕ}
    (hgt : ∀ p ∈ d.primeFactors, m < p) :
    ∑ n ∈ (Finset.Icc 1 z).filter (fun n => ∏ p ∈ n.primeFactors, p = d),
        ((m : ℝ) ^ bigOmega n) / (n : ℝ) ≤
      ∏ p ∈ d.primeFactors, ((m : ℝ) / ((p : ℝ) - (m : ℝ))) := by
  classical
  let A := (Finset.Icc 1 z).filter (fun n => ∏ p ∈ n.primeFactors, p = d)
  let B : Finset (d.primeFactors → ℕ) :=
    Fintype.piFinset (fun _ : d.primeFactors => Finset.Icc 1 z)
  have hprod_sum :
      ∏ p ∈ d.primeFactors, (∑ e ∈ Finset.Icc 1 z, ((m : ℝ) / (p : ℝ)) ^ e) =
        ∑ f ∈ B, ∏ p : d.primeFactors, ((m : ℝ) / (p.1 : ℝ)) ^ (f p) := by
    rw [← Finset.prod_attach d.primeFactors
      (fun p => ∑ e ∈ Finset.Icc 1 z, ((m : ℝ) / (p : ℝ)) ^ e)]
    simpa [B] using (Fintype.prod_sum (fun (p : d.primeFactors) (e : Finset.Icc 1 z) =>
      ((m : ℝ) / (p.1 : ℝ)) ^ (e.1))).symm |> fun _ => by
      -- Use Finset.prod_univ_sum directly
      exact (Finset.prod_univ_sum (t := fun _ : d.primeFactors => Finset.Icc 1 z)
        (f := fun (p : d.primeFactors) (e : ℕ) => ((m : ℝ) / (p.1 : ℝ)) ^ e))
  have hle_prod : ∏ p ∈ d.primeFactors, (∑ e ∈ Finset.Icc 1 z, ((m : ℝ) / (p : ℝ)) ^ e) ≤
      ∏ p ∈ d.primeFactors, ((m : ℝ) / ((p : ℝ) - (m : ℝ))) := by
    apply Finset.prod_le_prod
    · intro p _; apply Finset.sum_nonneg; intro e _; positivity
    · intro p hp
      have hpm : (m : ℝ) < (p : ℝ) := by exact_mod_cast hgt p hp
      have hp0 : (0 : ℝ) < (p : ℝ) := by
        have := (Nat.prime_of_mem_primeFactors hp).pos; exact_mod_cast this
      have hr1 : (m : ℝ) / (p : ℝ) < 1 := (div_lt_one hp0).mpr hpm
      have hgeom := geom_tail_le (by positivity) hr1 z
      have heq : ((m : ℝ) / (p : ℝ)) / (1 - (m : ℝ) / (p : ℝ)) =
          (m : ℝ) / ((p : ℝ) - (m : ℝ)) := by
        have hne : (p : ℝ) - (m : ℝ) ≠ 0 := by linarith
        field_simp [hp0.ne', hne]
      linarith
  refine le_trans ?_ (hprod_sum ▸ hle_prod)
  let enc : ℕ → (d.primeFactors → ℕ) := fun n p => n.factorization p.1
  have hpf_eq : ∀ n ∈ A, n.primeFactors = d.primeFactors := by
    intro n hn
    have hrad : ∏ p ∈ n.primeFactors, p = d := (Finset.mem_filter.mp hn).2
    have h1 : (∏ p ∈ n.primeFactors, p).primeFactors = n.primeFactors :=
      primeFactors_prod_of_primes (fun p hp => Nat.prime_of_mem_primeFactors hp)
    rw [← h1, hrad]
  have henc_mem : ∀ n ∈ A, enc n ∈ B := by
    intro n hn
    have hn1z := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
    have hpf := hpf_eq n hn
    rw [Fintype.mem_piFinset]
    intro p
    rw [Finset.mem_Icc]
    have hp_mem : p.1 ∈ n.primeFactors := by rw [hpf]; exact p.2
    have hprime := Nat.prime_of_mem_primeFactors hp_mem
    have hdvd := Nat.dvd_of_mem_primeFactors hp_mem
    have hge1 : 1 ≤ n.factorization p.1 :=
      (hprime.pow_dvd_iff_le_factorization (by omega)).mp (by simpa using hdvd)
    have hle_n : n.factorization p.1 ≤ n := by
      have hp2 : 2 ≤ p.1 := hprime.two_le
      have hpow : p.1 ^ (n.factorization p.1) ≤ n :=
        Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n p.1)
      have hlt : n.factorization p.1 < 2 ^ (n.factorization p.1) := Nat.lt_two_pow_self
      have h2p : 2 ^ (n.factorization p.1) ≤ p.1 ^ (n.factorization p.1) :=
        Nat.pow_le_pow_left hp2 _
      omega
    exact ⟨hge1, hle_n.trans hn1z.2⟩
  have henc_inj : Set.InjOn enc A := by
    intro n₁ hn₁ n₂ hn₂ heq
    have h1pos : n₁ ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn₁).1).1; omega
    have h2pos : n₂ ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn₂).1).1; omega
    have hpf1 := hpf_eq n₁ hn₁
    have hpf2 := hpf_eq n₂ hn₂
    rw [← Nat.prod_factorization_pow_eq_self h1pos, ← Nat.prod_factorization_pow_eq_self h2pos]
    simp only [Finsupp.prod, Nat.support_factorization, hpf1, hpf2]
    apply Finset.prod_congr rfl
    intro p hp
    have := congrFun heq ⟨p, hp⟩
    dsimp [enc] at this
    rw [this]
  have hterm : ∀ n ∈ A,
      ((m : ℝ) ^ bigOmega n) / (n : ℝ) =
        ∏ p : d.primeFactors, ((m : ℝ) / (p.1 : ℝ)) ^ (enc n p) := by
    intro n hn
    have hn_pos : n ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1; omega
    have hpf := hpf_eq n hn
    have hn_prod : (n : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) ^ (n.factorization p) := by
      have hnat := Nat.prod_factorization_pow_eq_self hn_pos
      simp only [Finsupp.prod, Nat.support_factorization, hpf] at hnat
      conv_lhs => rw [← hnat]
      rw [Nat.cast_prod]
      apply Finset.prod_congr rfl
      intro p _; push_cast; rfl
    have hbo : bigOmega n = ∑ p ∈ d.primeFactors, n.factorization p := by
      unfold bigOmega; rw [hpf]
    rw [hbo, hn_prod]
    symm
    simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, enc]
    rw [Finset.sum_coe_sort d.primeFactors (fun p => n.factorization p),
        Finset.prod_coe_sort d.primeFactors (fun p => (p : ℝ) ^ (n.factorization p))]
  rw [Finset.sum_congr rfl hterm]
  have hsum_img := (Finset.sum_image (f := fun f : d.primeFactors → ℕ =>
      ∏ p : d.primeFactors, ((m : ℝ) / (p.1 : ℝ)) ^ (f p))
    (fun a ha b hb h => henc_inj ha hb h)).symm
  rw [hsum_img]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro f hf
    rw [Finset.mem_image] at hf
    obtain ⟨n, hn, rfl⟩ := hf
    exact henc_mem n hn
  · intro f _ _
    apply Finset.prod_nonneg
    intro p _
    positivity

/- Part 5: Modular Selberg sieve core theorem -/

private noncomputable def selbergPhi (m d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, (((p : ℝ) - (m : ℝ)) / (m : ℝ))

private noncomputable def selbergS (m Q z : ℕ) : ℝ :=
  ∑ r ∈ (Finset.Icc 1 z).filter (fun d => Squarefree d ∧ d.Coprime Q), (1 : ℝ) / selbergPhi m r

private lemma selbergPhi_pos {m d : ℕ} (hm : 0 < m)
    (hgt : ∀ p ∈ d.primeFactors, m < p) : 0 < selbergPhi m d := by
  apply Finset.prod_pos
  intro p hp
  have hpm : (m : ℝ) < (p : ℝ) := by exact_mod_cast hgt p hp
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  exact div_pos (by linarith) hmR

private lemma selbergPhi_mul {m a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : Nat.Coprime a b) :
    selbergPhi m (a * b) = selbergPhi m a * selbergPhi m b := by
  unfold selbergPhi
  rw [Nat.primeFactors_mul ha hb, Finset.prod_union (primeFactors_mul_disjoint hcop)]

private lemma selbergS_pos {m Q z : ℕ} (hm : 0 < m) (hz : 1 ≤ z)
    (hgt : ∀ d ∈ (Finset.Icc 1 z).filter (fun d => Squarefree d ∧ d.Coprime Q),
      ∀ p ∈ d.primeFactors, m < p) :
    0 < selbergS m Q z := by
  let D := (Finset.Icc 1 z).filter (fun d => Squarefree d ∧ d.Coprime Q)
  have h1D : 1 ∈ D := by
    simp only [D, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_rfl, hz⟩, squarefree_one, Nat.coprime_one_left Q⟩
  have h1 : (0 : ℝ) < (1 : ℝ) / selbergPhi m 1 := by
    have : selbergPhi m 1 = 1 := by simp [selbergPhi]
    rw [this]; norm_num
  exact lt_of_lt_of_le h1 (Finset.single_le_sum (f := fun r => (1 : ℝ) / selbergPhi m r)
    (fun r hr => by have := selbergPhi_pos hm (hgt r hr); positivity) h1D)

/-- Core Selberg sieve upper bound: for `m` distinct offsets `< M`, `Q = M!`, `2 ≤ z`,
the number of `a < X` with all `a + h r` prime is at most `(z + 1) + X / selbergS m Q z + z^4`. -/
private lemma selberg_sieve_upper {m M X z : ℕ} (hm : 0 < m) (hmM : m ≤ M) (hz2 : 2 ≤ z)
    (h : Fin m → ℕ) (hdist : Function.Injective h) (hbound : ∀ r, h r < M) :
    (((Finset.range X).filter (fun a => ∀ r : Fin m, (a + h r).Prime)).card : ℝ) ≤
      (z + 1 : ℝ) + (X : ℝ) / selbergS m M.factorial z + (z : ℝ) ^ 4 := by
  classical
  let Q := M.factorial
  let P : ℕ → ℕ := fun a => ∏ r : Fin m, (a + h r)
  let D : Finset ℕ := (Finset.Icc 1 z).filter (fun d => Squarefree d ∧ d.Coprime Q)
  have h1D : 1 ∈ D := by
    simp only [D, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_rfl, by omega⟩, squarefree_one, Nat.coprime_one_left Q⟩
  have hD_prop : ∀ d ∈ D, 1 ≤ d ∧ d ≤ z ∧ Squarefree d ∧ d.Coprime Q := by
    intro d hd
    rw [Finset.mem_filter, Finset.mem_Icc] at hd
    exact ⟨hd.1.1, hd.1.2, hd.2.1, hd.2.2⟩
  have hD_prime_gt : ∀ d ∈ D, ∀ p ∈ d.primeFactors, m < p := by
    intro d hd p hp
    have ⟨_, _, _, hcop⟩ := hD_prop d hd
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hMlt : M < p := by
      by_contra hle; push Not at hle
      have h1 := Nat.dvd_gcd hpd (Nat.dvd_factorial hpr.pos hle)
      rw [hcop.gcd_eq_one] at h1
      exact hpr.ne_one (Nat.dvd_one.mp h1)
    omega
  have hdiv_mem_D : ∀ {d r : ℕ}, d ∈ D → r ∣ d → r ∈ D := by
    intro d r hd hrd
    have ⟨hd1, hdz, hsq, hcop⟩ := hD_prop d hd
    have hr_pos : 1 ≤ r := Nat.pos_of_dvd_of_pos hrd (by omega)
    have hr_le : r ≤ z := (Nat.le_of_dvd (by omega) hrd).trans hdz
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hr_pos, hr_le⟩, hsq.squarefree_of_dvd hrd, hcop.coprime_dvd_left hrd⟩
  let μ : ℕ → ℝ := fun d => (-1 : ℝ) ^ d.primeFactors.card
  let hfun : ℕ → ℝ := fun d => ((m : ℝ) ^ d.primeFactors.card) / (d : ℝ)
  have hμ_mul : ∀ {a b : ℕ}, a ≠ 0 → b ≠ 0 → Nat.Coprime a b → μ (a * b) = μ a * μ b := by
    intro a b ha hb hcop
    dsimp [μ]
    rw [Nat.primeFactors_mul ha hb, Finset.card_union_of_disjoint (primeFactors_mul_disjoint hcop), pow_add]
  have hμ_sq : ∀ d : ℕ, μ d * μ d = 1 := by
    intro d; dsimp [μ]; rw [← mul_pow]; norm_num
  have hh_pos : ∀ d ∈ D, 0 < hfun d := by
    intro d hd
    have hd1 := (hD_prop d hd).1
    dsimp [hfun]; positivity
  have hS_pos : 0 < selbergS m Q z := selbergS_pos hm (by omega) hD_prime_gt
  let u : ℕ → ℝ := fun r => μ r / (selbergS m Q z * selbergPhi m r)
  let lam : ℕ → ℝ := fun d => (1 / hfun d) * ∑ r ∈ D.filter (fun r => d ∣ r), μ (r / d) * u r
  have hlam1 : lam 1 = 1 := by
    have hh1 : hfun 1 = 1 := by simp [hfun]
    have hfil1 : D.filter (fun r => 1 ∣ r) = D := by ext r; simp
    dsimp [lam]
    rw [hh1, div_one, one_mul, hfil1]
    have hterm : ∀ r ∈ D, μ (r / 1) * u r = ((1 : ℝ) / selbergPhi m r) / selbergS m Q z := by
      intro r _
      rw [Nat.div_one]
      dsimp [u]
      rw [← mul_div_assoc, hμ_sq]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
    exact div_self hS_pos.ne'
  have hinv : ∀ r ∈ D, ∑ d ∈ D.filter (fun d => r ∣ d), lam d * hfun d = u r := by
    intro r hr
    have hterm : ∀ d ∈ D.filter (fun d => r ∣ d),
        lam d * hfun d = ∑ t ∈ D.filter (fun t => d ∣ t), μ (t / d) * u t := by
      intro d hd
      have hdD := (Finset.mem_filter.mp hd).1
      dsimp [lam]
      rw [mul_assoc, mul_comm _ (hfun d), ← mul_assoc, one_div_mul_cancel (hh_pos d hdD).ne', one_mul]
    rw [Finset.sum_congr rfl hterm]
    have hswap :
        ∑ d ∈ D.filter (fun d => r ∣ d), ∑ t ∈ D.filter (fun t => d ∣ t), μ (t / d) * u t =
        ∑ t ∈ D.filter (fun t => r ∣ t), u t *
          (∑ d ∈ t.divisors.filter (fun d => r ∣ d), μ (t / d)) := by
      have hpush : ∀ d : ℕ,
          (if r ∣ d then ∑ t ∈ D, if d ∣ t then μ (t / d) * u t else 0 else 0) =
          ∑ t ∈ D, if r ∣ d ∧ d ∣ t then μ (t / d) * u t else 0 := by
        intro d
        by_cases hrd : r ∣ d
        · simp [hrd]
        · simp [hrd]
      simp_rw [Finset.sum_filter, hpush]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t ht
      by_cases hrt : r ∣ t
      · rw [if_pos hrt, Finset.mul_sum]
        have hsub : t.divisors ⊆ D := fun d hd => hdiv_mem_D ht (Nat.dvd_of_mem_divisors hd)
        have hlhs' : ∑ d ∈ D, (if r ∣ d ∧ d ∣ t then μ (t / d) * u t else 0) =
            ∑ d ∈ t.divisors, (if r ∣ d then μ (t / d) * u t else 0) := by
          calc ∑ d ∈ D, (if r ∣ d ∧ d ∣ t then μ (t / d) * u t else 0)
              = ∑ d ∈ t.divisors, (if r ∣ d ∧ d ∣ t then μ (t / d) * u t else 0) := by
                symm
                apply Finset.sum_subset hsub
                intro d _ hnt
                have hnd : ¬ d ∣ t := fun hdvd =>
                  hnt (Nat.mem_divisors.mpr ⟨hdvd, (hD_prop t ht).2.2.1.ne_zero⟩)
                simp [hnd]
            _ = ∑ d ∈ t.divisors, (if r ∣ d then μ (t / d) * u t else 0) := by
                apply Finset.sum_congr rfl
                intro d hd
                simp [Nat.dvd_of_mem_divisors hd]
        rw [hlhs']
        apply Finset.sum_congr rfl
        intro d _
        split_ifs <;> ring
      · rw [if_neg hrt]
        apply Finset.sum_eq_zero
        intro d _
        by_cases hcond : r ∣ d ∧ d ∣ t
        · exact False.elim (hrt (dvd_trans hcond.1 hcond.2))
        · simp [hcond]
    rw [hswap]
    have hmob : ∀ t ∈ D.filter (fun t => r ∣ t),
        ∑ d ∈ t.divisors.filter (fun d => r ∣ d), μ (t / d) = if t = r then 1 else 0 := by
      intro t ht
      rw [Finset.mem_filter] at ht
      have hsq_t := (hD_prop t ht.1).2.2.1
      have hsq_tr : Squarefree (t / r) := squarefree_div hsq_t ht.2
      have hbij : ∑ d ∈ t.divisors.filter (fun d => r ∣ d), μ (t / d) =
          ∑ s ∈ (t / r).primeFactors.powerset, (-1 : ℝ) ^ s.card := by
        refine Finset.sum_bij (fun d _ => (t / d).primeFactors) ?_ ?_ ?_ ?_
        · intro d hd
          rw [Finset.mem_filter, Nat.mem_divisors] at hd
          rw [Finset.mem_powerset]
          have hdvd : t / d ∣ t / r := by
            obtain ⟨q, hq⟩ := hd.2
            obtain ⟨w, hw⟩ := hd.1.1
            have ht0 : t ≠ 0 := hd.1.2
            have hd0 : d ≠ 0 := by rintro rfl; simp at hw; exact ht0 hw
            have hr0 : r ≠ 0 := by rintro rfl; simp at hq; exact hd0 hq
            refine ⟨q, ?_⟩
            have h1 : t = r * (q * w) := by rw [hw, hq]; ring
            have h2 : t / d = w := by rw [hw, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd0)]
            have h3 : t / r = q * w := by rw [h1, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hr0)]
            rw [h2, h3, mul_comm]
          exact Nat.primeFactors_mono hdvd hsq_tr.ne_zero
        · intro d₁ hd₁ d₂ hd₂ heq
          rw [Finset.mem_filter, Nat.mem_divisors] at hd₁ hd₂
          have h1 := prod_primeFactors_eq_of_squarefree (squarefree_div hsq_t hd₁.1.1)
          have h2 := prod_primeFactors_eq_of_squarefree (squarefree_div hsq_t hd₂.1.1)
          have hdiv_eq : t / d₁ = t / d₂ := by rw [← h1, ← h2, heq]
          have hmul1 := Nat.mul_div_cancel' hd₁.1.1
          have hmul2 := Nat.mul_div_cancel' hd₂.1.1
          have hpos : 0 < t / d₁ := Nat.pos_of_ne_zero (squarefree_div hsq_t hd₁.1.1).ne_zero
          have : d₁ * (t / d₁) = d₂ * (t / d₁) := by rw [hmul1, hdiv_eq, hmul2]
          exact Nat.eq_of_mul_eq_mul_right hpos this
        · intro s hs
          let q := ∏ p ∈ s, p
          have hq_dvd : q ∣ t / r := by
            rw [← prod_primeFactors_eq_of_squarefree hsq_tr]
            exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.mem_powerset.mp hs)
          have hq_pos : 0 < q := by
            apply Finset.prod_pos
            intro p hp
            exact (Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hs hp)).pos
          let d := t / q
          have hq_dvd_t : q ∣ t := dvd_trans hq_dvd (Nat.div_dvd_of_dvd ht.2)
          have hd_dvd_t : d ∣ t := Nat.div_dvd_of_dvd hq_dvd_t
          have hr_dvd_d : r ∣ d := by
            obtain ⟨w, hw⟩ := hq_dvd
            have htr : t = r * (q * w) := by rw [← Nat.mul_div_cancel' ht.2, hw]
            refine ⟨w, ?_⟩
            dsimp [d]
            have : t = q * (r * w) := by rw [htr]; ring
            rw [this, Nat.mul_div_cancel_left _ hq_pos]
          refine ⟨d, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd_dvd_t, hsq_t.ne_zero⟩, hr_dvd_d⟩, ?_⟩
          have htd : t / d = q := by
            have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd_t (Nat.pos_of_ne_zero hsq_t.ne_zero)
            have h1 : d * q = t := by dsimp [d]; rw [mul_comm, Nat.mul_div_cancel' hq_dvd_t]
            rw [← h1, Nat.mul_div_cancel_left _ hd0]
          rw [htd]
          exact primeFactors_prod_of_primes (fun p hp =>
            Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hs hp))
        · intro d _; rfl
      rw [hbij, sum_neg_one_pow_subsets]
      have hemp : (t / r).primeFactors = ∅ ↔ t = r := by
        have hpos_tr : t / r ≠ 0 := hsq_tr.ne_zero
        rw [Nat.primeFactors_eq_empty]
        constructor
        · rintro (h0 | h1)
          · exact False.elim (hpos_tr h0)
          · have := Nat.mul_div_cancel' ht.2
            rw [h1, mul_one] at this
            exact this.symm
        · rintro rfl
          right
          exact Nat.div_self (Nat.pos_of_ne_zero hsq_t.ne_zero)
      simp [hemp]
    have hfin : ∑ t ∈ D.filter (fun t => r ∣ t), u t *
        (∑ d ∈ t.divisors.filter (fun d => r ∣ d), μ (t / d)) =
        ∑ t ∈ D.filter (fun t => r ∣ t), if t = r then u t else 0 := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [hmob t ht]
      split_ifs <;> ring
    rw [hfin, Finset.sum_ite_eq']
    simp [hr]
  have hlam_abs : ∀ d ∈ D, |lam d| ≤ 1 := by
    intro d hd
    have ⟨hd1, hdz, hsq_d, hcop_d⟩ := hD_prop d hd
    have hinv_h : 1 / hfun d = (d : ℝ) / ((m : ℝ) ^ d.primeFactors.card) := by
      dsimp [hfun]; rw [one_div_div]
    have hfact : lam d = (μ d / selbergS m Q z) * ((∑ a ∈ d.divisors, (1 : ℝ) / selbergPhi m a) *
        (∑ t ∈ D.filter (fun t => Nat.Coprime t d ∧ t ≤ z / d), (1 : ℝ) / selbergPhi m t)) := by
      dsimp [lam]
      have hsum_r : ∑ r ∈ D.filter (fun r => d ∣ r), μ (r / d) * u r =
          (μ d / (selbergS m Q z * selbergPhi m d)) *
            ∑ t ∈ D.filter (fun t => Nat.Coprime t d ∧ t ≤ z / d), (1 : ℝ) / selbergPhi m t := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun r _ => r / d) ?_ ?_ ?_ ?_
        · intro r hr
          rw [Finset.mem_filter] at hr ⊢
          have hsq_r := (hD_prop r hr.1).2.2.1
          have hrz := (hD_prop r hr.1).2.1
          refine ⟨hdiv_mem_D hr.1 (Nat.div_dvd_of_dvd hr.2),
            (coprime_div_of_squarefree hsq_r hr.2).symm, Nat.div_le_div_right hrz⟩
        · intro r₁ hr₁ r₂ hr₂ heq
          rw [Finset.mem_filter] at hr₁ hr₂
          rw [← Nat.mul_div_cancel' hr₁.2, ← Nat.mul_div_cancel' hr₂.2, heq]
        · intro t ht
          rw [Finset.mem_filter] at ht
          have ⟨ht1, _, hsq_t, hcop_t⟩ := hD_prop t ht.1
          have hdt_le : d * t ≤ z :=
            (Nat.mul_le_mul_left d ht.2.2).trans (Nat.mul_div_le z d)
          have hsq_dt : Squarefree (d * t) := (Nat.squarefree_mul ht.2.1.symm).mpr ⟨hsq_d, hsq_t⟩
          have hcop_dt : (d * t).Coprime Q := hcop_d.mul_left hcop_t
          have hdt_D : d * t ∈ D := by
            rw [Finset.mem_filter, Finset.mem_Icc]
            exact ⟨⟨by nlinarith, hdt_le⟩, hsq_dt, hcop_dt⟩
          refine ⟨d * t, Finset.mem_filter.mpr ⟨hdt_D, dvd_mul_right d t⟩,
            Nat.mul_div_cancel_left t (by omega)⟩
        · intro r hr
          rw [Finset.mem_filter] at hr
          have hsq_r := (hD_prop r hr.1).2.2.1
          have hcop_dt := coprime_div_of_squarefree hsq_r hr.2
          have htd0 : r / d ≠ 0 := (squarefree_div hsq_r hr.2).ne_zero
          have hμ_r : μ r = μ d * μ (r / d) := by
            conv_lhs => rw [← Nat.mul_div_cancel' hr.2]
            exact hμ_mul hsq_d.ne_zero htd0 hcop_dt
          have hφ_r : selbergPhi m r = selbergPhi m d * selbergPhi m (r / d) := by
            conv_lhs => rw [← Nat.mul_div_cancel' hr.2]
            exact selbergPhi_mul hsq_d.ne_zero htd0 hcop_dt
          dsimp [u]
          rw [hμ_r, hφ_r]
          have h1 : μ (r / d) * (μ d * μ (r / d)) = μ d := by
            calc μ (r / d) * (μ d * μ (r / d)) = μ d * (μ (r / d) * μ (r / d)) := by ring
              _ = μ d := by rw [hμ_sq, mul_one]
          calc μ (r / d) * (μ d * μ (r / d) / (selbergS m Q z * (selbergPhi m d * selbergPhi m (r / d))))
              = (μ (r / d) * (μ d * μ (r / d))) / (selbergS m Q z * (selbergPhi m d * selbergPhi m (r / d))) := by ring
            _ = μ d / (selbergS m Q z * (selbergPhi m d * selbergPhi m (r / d))) := by rw [h1]
            _ = μ d / (selbergS m Q z * selbergPhi m d) * (1 / selbergPhi m (r / d)) := by ring
      rw [hsum_r, hinv_h, selberg_mobius_expand hm d hsq_d]
      have hdiv_phi : (∑ b ∈ d.divisors, selbergPhi m b) / selbergPhi m d =
          ∑ a ∈ d.divisors, (1 : ℝ) / selbergPhi m a := by
        rw [Finset.sum_div]
        refine Finset.sum_bij (fun b _ => d / b) ?_ ?_ ?_ ?_
        · intro b hb; exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hb), hsq_d.ne_zero⟩
        · intro b₁ hb₁ b₂ hb₂ heq
          have h1 := Nat.dvd_of_mem_divisors hb₁
          have h2 := Nat.dvd_of_mem_divisors hb₂
          have hpos : 0 < d / b₁ := Nat.pos_of_ne_zero (squarefree_div hsq_d h1).ne_zero
          have : b₁ * (d / b₁) = b₂ * (d / b₁) := by
            rw [Nat.mul_div_cancel' h1, heq, Nat.mul_div_cancel' h2]
          exact Nat.eq_of_mul_eq_mul_right hpos this
        · intro a ha
          have h1 := Nat.dvd_of_mem_divisors ha
          refine ⟨d / a, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd h1, hsq_d.ne_zero⟩,
            Nat.div_div_self h1 hsq_d.ne_zero⟩
        · intro b hb
          have hbd := Nat.dvd_of_mem_divisors hb
          have hb0 : b ≠ 0 := by intro h0; rw [h0] at hbd; exact hsq_d.ne_zero (zero_dvd_iff.mp hbd)
          have hdb0 : d / b ≠ 0 := (squarefree_div hsq_d hbd).ne_zero
          have hcop_b := coprime_div_of_squarefree hsq_d hbd
          have hφd : selbergPhi m d = selbergPhi m b * selbergPhi m (d / b) := by
            conv_lhs => rw [← Nat.mul_div_cancel' hbd]
            exact selbergPhi_mul hb0 hdb0 hcop_b
          have hφb_ne : selbergPhi m b ≠ 0 := (selbergPhi_pos hm (hD_prime_gt b (hdiv_mem_D hd hbd))).ne'
          rw [hφd]
          field_simp [hφb_ne]
      have hrearr :
          (∑ b ∈ d.divisors, selbergPhi m b) *
            ((μ d / (selbergS m Q z * selbergPhi m d)) *
              ∑ t ∈ D.filter (fun t => Nat.Coprime t d ∧ t ≤ z / d), (1 : ℝ) / selbergPhi m t) =
          (μ d / selbergS m Q z) * (((∑ b ∈ d.divisors, selbergPhi m b) / selbergPhi m d) *
            ∑ t ∈ D.filter (fun t => Nat.Coprime t d ∧ t ≤ z / d), (1 : ℝ) / selbergPhi m t) := by
        have hφd_ne : selbergPhi m d ≠ 0 := (selbergPhi_pos hm (hD_prime_gt d hd)).ne'
        field_simp [hφd_ne, hS_pos.ne']
      change (∑ b ∈ d.divisors, selbergPhi m b) * _ = _
      rw [hrearr, hdiv_phi]
    rw [hfact]
    have hprod_le_S :
        (∑ a ∈ d.divisors, (1 : ℝ) / selbergPhi m a) *
          (∑ t ∈ D.filter (fun t => Nat.Coprime t d ∧ t ≤ z / d), (1 : ℝ) / selbergPhi m t) ≤
          selbergS m Q z := by
      let T := D.filter (fun t => Nat.Coprime t d ∧ t ≤ z / d)
      change (∑ a ∈ d.divisors, (1 : ℝ) / selbergPhi m a) * (∑ t ∈ T, (1 : ℝ) / selbergPhi m t) ≤ _
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      have heq_img :
          ∑ p ∈ d.divisors ×ˢ T, ((1 : ℝ) / selbergPhi m p.1) * ((1 : ℝ) / selbergPhi m p.2) =
          ∑ r ∈ (d.divisors ×ˢ T).image (fun p => p.1 * p.2), (1 : ℝ) / selbergPhi m r := by
        symm
        rw [Finset.sum_image]
        · apply Finset.sum_congr rfl
          intro p hp
          rw [Finset.mem_product] at hp
          have ha_dvd := Nat.dvd_of_mem_divisors hp.1
          have ha0 : p.1 ≠ 0 := by intro h0; rw [h0] at ha_dvd; exact hsq_d.ne_zero (zero_dvd_iff.mp ha_dvd)
          have ht0 : p.2 ≠ 0 := (hD_prop p.2 (Finset.mem_filter.mp hp.2).1).2.2.1.ne_zero
          have hcop_at : Nat.Coprime p.1 p.2 :=
            ((Finset.mem_filter.mp hp.2).2.1.coprime_dvd_right ha_dvd).symm
          rw [selbergPhi_mul ha0 ht0 hcop_at]
          ring
        · intro p₁ hp₁ p₂ hp₂ heq
          dsimp only at heq
          rw [Finset.mem_coe, Finset.mem_product] at hp₁ hp₂
          have ha1 := Nat.dvd_of_mem_divisors hp₁.1
          have ha2 := Nat.dvd_of_mem_divisors hp₂.1
          have ht1 := (Finset.mem_filter.mp hp₁.2).2.1
          have ht2 := (Finset.mem_filter.mp hp₂.2).2.1
          have hgcd1 : Nat.gcd (p₁.1 * p₁.2) d = p₁.1 := by
            rw [Nat.Coprime.gcd_mul_right_cancel p₁.1 ht1, Nat.gcd_eq_left ha1]
          have hgcd2 : Nat.gcd (p₂.1 * p₂.2) d = p₂.1 := by
            rw [Nat.Coprime.gcd_mul_right_cancel p₂.1 ht2, Nat.gcd_eq_left ha2]
          have hp1_eq : p₁.1 = p₂.1 := by rw [← hgcd1, ← hgcd2, heq]
          have ha1_pos : 0 < p₁.1 := Nat.pos_of_dvd_of_pos ha1 (by omega)
          have hp2_eq : p₁.2 = p₂.2 := Nat.eq_of_mul_eq_mul_left ha1_pos (hp1_eq ▸ heq)
          exact Prod.ext hp1_eq hp2_eq
      rw [heq_img]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro r hr
        rw [Finset.mem_image] at hr
        obtain ⟨⟨a, t⟩, hp, rfl⟩ := hr
        rw [Finset.mem_product] at hp
        have ha_dvd := Nat.dvd_of_mem_divisors hp.1
        have haD := hdiv_mem_D hd ha_dvd
        have ht_fil := Finset.mem_filter.mp hp.2
        have ⟨ht1, _, hsq_t, hcop_t⟩ := hD_prop t ht_fil.1
        have ⟨ha1, _, hsq_a, hcop_a⟩ := hD_prop a haD
        have hcop_at : Nat.Coprime a t := (ht_fil.2.1.coprime_dvd_right ha_dvd).symm
        have ha_le_d : a ≤ d := Nat.le_of_dvd (by omega) ha_dvd
        have hat_le : a * t ≤ z :=
          (Nat.mul_le_mul ha_le_d ht_fil.2.2).trans (Nat.mul_div_le z d)
        rw [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by nlinarith, hat_le⟩,
          (Nat.squarefree_mul hcop_at).mpr ⟨hsq_a, hsq_t⟩, hcop_a.mul_left hcop_t⟩
      · intro r hr _
        have := selbergPhi_pos hm (hD_prime_gt r hr); positivity
    have hnonneg : 0 ≤ (∑ a ∈ d.divisors, (1 : ℝ) / selbergPhi m a) *
        (∑ t ∈ D.filter (fun t => Nat.Coprime t d ∧ t ≤ z / d), (1 : ℝ) / selbergPhi m t) := by
      apply mul_nonneg <;> apply Finset.sum_nonneg <;> intro x hx
      · have := selbergPhi_pos hm (hD_prime_gt x (hdiv_mem_D hd (Nat.dvd_of_mem_divisors hx))); positivity
      · have := selbergPhi_pos hm (hD_prime_gt x (Finset.mem_filter.mp hx).1); positivity
    have hμ_abs : |μ d| = 1 := by simp [μ]
    rw [abs_mul, abs_div, hμ_abs, abs_of_pos hS_pos, abs_of_nonneg hnonneg, one_div]
    calc (selbergS m Q z)⁻¹ * ((∑ a ∈ d.divisors, (1 : ℝ) / selbergPhi m a) *
          (∑ t ∈ D.filter (fun t => Nat.Coprime t d ∧ t ≤ z / d), (1 : ℝ) / selbergPhi m t))
        ≤ (selbergS m Q z)⁻¹ * selbergS m Q z := mul_le_mul_of_nonneg_left hprod_le_S (by positivity)
      _ = 1 := inv_mul_cancel₀ hS_pos.ne'
  -- Step A: Upper bound target count
  let Target := (Finset.range X).filter (fun a => ∀ r : Fin m, (a + h r).Prime)
  have htarget_le : (Target.card : ℝ) ≤ (z + 1 : ℝ) +
      ∑ a ∈ Finset.range X, (∑ d ∈ D.filter (fun d => d ∣ P a), lam d) ^ 2 := by
    have hsplit : Target.card ≤ (Finset.range (z + 1)).card +
        (Target.filter (fun a => z < a)).card := by
      have hsub : Target ⊆ Finset.range (z + 1) ∪ Target.filter (fun a => z < a) := by
        intro a ha
        by_cases hlt : a < z + 1
        · exact Finset.mem_union_left _ (Finset.mem_range.mpr hlt)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha, by omega⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hbig_le : ((Target.filter (fun a => z < a)).card : ℝ) ≤
        ∑ a ∈ Finset.range X, (∑ d ∈ D.filter (fun d => d ∣ P a), lam d) ^ 2 := by
      have hsubX : Target.filter (fun a => z < a) ⊆ Finset.range X :=
        (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      have h1 : ((Target.filter (fun a => z < a)).card : ℝ) =
          ∑ _a ∈ Target.filter (fun a => z < a), (1 : ℝ) := by simp
      rw [h1]
      refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsubX (fun _ _ _ => sq_nonneg _))
      apply Finset.sum_le_sum
      intro a ha
      rw [Finset.mem_filter] at ha
      have ha_prime : ∀ r : Fin m, (a + h r).Prime := (Finset.mem_filter.mp ha.1).2
      have hfil_one : D.filter (fun d => d ∣ P a) = {1} := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · intro ⟨hdD, hdvd⟩
          by_contra hdne1
          have ⟨hd1, hdz, _, _⟩ := hD_prop d hdD
          let p := d.minFac
          have hp : p.Prime := Nat.minFac_prime hdne1
          have hpd : p ∣ d := Nat.minFac_dvd d
          have hpP : p ∣ ∏ r : Fin m, (a + h r) := dvd_trans hpd hdvd
          obtain ⟨r, -, hpr⟩ := (hp.prime.dvd_finsetProd_iff _).mp hpP
          have hpeq : p = a + h r := (Nat.prime_dvd_prime_iff_eq hp (ha_prime r)).mp hpr
          have hple : p ≤ z := (Nat.le_of_dvd (by omega) hpd).trans hdz
          omega
        · rintro rfl
          exact ⟨h1D, one_dvd _⟩
      rw [hfil_one, Finset.sum_singleton, hlam1]
      norm_num
    have hcardR : (Target.card : ℝ) ≤ (z + 1 : ℝ) + ((Target.filter (fun a => z < a)).card : ℝ) := by
      have : (Target.card : ℝ) ≤ ((Finset.range (z + 1)).card + (Target.filter (fun a => z < a)).card : ℕ) := by
        exact_mod_cast hsplit
      simpa [Finset.card_range] using this
    linarith
  -- Step B: Expand quadratic form
  have hexpand :
      ∑ a ∈ Finset.range X, (∑ d ∈ D.filter (fun d => d ∣ P a), lam d) ^ 2 =
        ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ *
          (((Finset.range X).filter (fun a => Nat.lcm d₁ d₂ ∣ P a)).card : ℝ) := by
    have hsq : ∀ a : ℕ, (∑ d ∈ D.filter (fun d => d ∣ P a), lam d) ^ 2 =
        ∑ d₁ ∈ D, ∑ d₂ ∈ D, if Nat.lcm d₁ d₂ ∣ P a then lam d₁ * lam d₂ else 0 := by
      intro a
      rw [sq, Finset.sum_mul_sum]
      simp_rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d₁ _
      by_cases h1 : d₁ ∣ P a
      · rw [if_pos h1]
        apply Finset.sum_congr rfl
        intro d₂ _
        by_cases h2 : d₂ ∣ P a
        · simp [h2, Nat.lcm_dvd h1 h2]
        · have hnot : ¬ Nat.lcm d₁ d₂ ∣ P a := fun hl => h2 (dvd_trans (Nat.dvd_lcm_right _ _) hl)
          simp [h2, hnot]
      · rw [if_neg h1]
        symm
        apply Finset.sum_eq_zero
        intro d₂ _
        have hnot : ¬ Nat.lcm d₁ d₂ ∣ P a := fun hl => h1 (dvd_trans (Nat.dvd_lcm_left _ _) hl)
        simp [hnot]
    simp_rw [hsq]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d₁ _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d₂ _
    rw [Finset.card_filter]
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    split_ifs <;> ring
  -- Main term equals X / selbergS m Q z
  have hmain_eq :
      ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ * ((X : ℝ) * hfun (Nat.lcm d₁ d₂)) =
        (X : ℝ) / selbergS m Q z := by
    have hfactor : ∀ d₁ ∈ D, ∀ d₂ ∈ D,
        hfun (Nat.lcm d₁ d₂) = hfun d₁ * hfun d₂ *
          ∑ r ∈ D.filter (fun r => r ∣ d₁ ∧ r ∣ d₂), selbergPhi m r := by
      intro d₁ hd₁ d₂ hd₂
      have ⟨_, _, hsq1, _⟩ := hD_prop d₁ hd₁
      have ⟨_, _, hsq2, _⟩ := hD_prop d₂ hd₂
      let g₀ := Nat.gcd d₁ d₂
      let ℓ := Nat.lcm d₁ d₂
      have hg₀D : g₀ ∈ D := hdiv_mem_D hd₁ (Nat.gcd_dvd_left d₁ d₂)
      have hsq_g : Squarefree g₀ := (hD_prop g₀ hg₀D).2.2.1
      have hlg : (ℓ : ℝ) * (g₀ : ℝ) = (d₁ : ℝ) * (d₂ : ℝ) := by
        exact_mod_cast (mul_comm g₀ ℓ ▸ Nat.gcd_mul_lcm d₁ d₂)
      have hpf_card : ℓ.primeFactors.card + g₀.primeFactors.card =
          d₁.primeFactors.card + d₂.primeFactors.card := by
        rw [primeFactors_lcm hsq1.ne_zero hsq2.ne_zero,
            primeFactors_gcd hsq1.ne_zero hsq2.ne_zero]
        exact Finset.card_union_add_card_inter _ _
      have hh_rel : hfun ℓ = hfun d₁ * hfun d₂ * ((g₀ : ℝ) / ((m : ℝ) ^ g₀.primeFactors.card)) := by
        dsimp [hfun]
        have hd10 : (d₁ : ℝ) ≠ 0 := by exact_mod_cast hsq1.ne_zero
        have hd20 : (d₂ : ℝ) ≠ 0 := by exact_mod_cast hsq2.ne_zero
        have hl0 : (ℓ : ℝ) ≠ 0 := by exact_mod_cast (Nat.lcm_ne_zero hsq1.ne_zero hsq2.ne_zero)
        have hg0 : (g₀ : ℝ) ≠ 0 := by exact_mod_cast hsq_g.ne_zero
        have hm0 : (m : ℝ) ≠ 0 := by positivity
        have hpow_eq : (m : ℝ) ^ ℓ.primeFactors.card * (m : ℝ) ^ g₀.primeFactors.card =
            (m : ℝ) ^ d₁.primeFactors.card * (m : ℝ) ^ d₂.primeFactors.card := by
          rw [← pow_add, hpf_card, pow_add]
        field_simp [hd10, hd20, hl0, hg0, hm0]
        calc (m : ℝ) ^ ℓ.primeFactors.card * (d₁ : ℝ) * (d₂ : ℝ) * (m : ℝ) ^ g₀.primeFactors.card
            = ((m : ℝ) ^ ℓ.primeFactors.card * (m : ℝ) ^ g₀.primeFactors.card) * ((d₁ : ℝ) * (d₂ : ℝ)) := by ring
          _ = ((m : ℝ) ^ d₁.primeFactors.card * (m : ℝ) ^ d₂.primeFactors.card) * ((ℓ : ℝ) * (g₀ : ℝ)) := by
              rw [hpow_eq, hlg]
          _ = (ℓ : ℝ) * (m : ℝ) ^ d₁.primeFactors.card * (m : ℝ) ^ d₂.primeFactors.card * (g₀ : ℝ) := by ring
      rw [hh_rel, selberg_mobius_expand hm g₀ hsq_g]
      congr 1
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext r
      simp only [Nat.mem_divisors, Finset.mem_filter, g₀]
      constructor
      · intro ⟨hrg, _⟩
        exact ⟨hdiv_mem_D hg₀D hrg, dvd_trans hrg (Nat.gcd_dvd_left _ _),
          dvd_trans hrg (Nat.gcd_dvd_right _ _)⟩
      · intro ⟨_, h1, h2⟩
        exact ⟨Nat.dvd_gcd h1 h2, hsq_g.ne_zero⟩
    have hdiag :
        ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ * hfun (Nat.lcm d₁ d₂) =
        ∑ r ∈ D, selbergPhi m r * (∑ d ∈ D.filter (fun d => r ∣ d), lam d * hfun d) ^ 2 := by
      have h1 : ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ * hfun (Nat.lcm d₁ d₂) =
          ∑ d₁ ∈ D, ∑ d₂ ∈ D, ∑ r ∈ D,
            if r ∣ d₁ ∧ r ∣ d₂ then selbergPhi m r * (lam d₁ * hfun d₁) * (lam d₂ * hfun d₂) else 0 := by
        apply Finset.sum_congr rfl; intro d₁ hd₁
        apply Finset.sum_congr rfl; intro d₂ hd₂
        rw [hfactor d₁ hd₁ d₂ hd₂, ← mul_assoc, Finset.mul_sum, Finset.sum_filter]
        apply Finset.sum_congr rfl; intro r _
        split_ifs <;> ring
      rw [h1]
      calc ∑ d₁ ∈ D, ∑ d₂ ∈ D, ∑ r ∈ D,
              (if r ∣ d₁ ∧ r ∣ d₂ then selbergPhi m r * (lam d₁ * hfun d₁) * (lam d₂ * hfun d₂) else 0)
          = ∑ d₁ ∈ D, ∑ r ∈ D, ∑ d₂ ∈ D,
              (if r ∣ d₁ ∧ r ∣ d₂ then selbergPhi m r * (lam d₁ * hfun d₁) * (lam d₂ * hfun d₂) else 0) :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = ∑ r ∈ D, ∑ d₁ ∈ D, ∑ d₂ ∈ D,
              (if r ∣ d₁ ∧ r ∣ d₂ then selbergPhi m r * (lam d₁ * hfun d₁) * (lam d₂ * hfun d₂) else 0) :=
            Finset.sum_comm
        _ = ∑ r ∈ D, selbergPhi m r * (∑ d ∈ D.filter (fun d => r ∣ d), lam d * hfun d) ^ 2 := by
            apply Finset.sum_congr rfl; intro r _
            rw [sq, Finset.sum_mul_sum]
            simp_rw [Finset.sum_filter]
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro d₁ _
            by_cases h1 : r ∣ d₁
            · rw [if_pos h1, Finset.mul_sum]
              apply Finset.sum_congr rfl; intro d₂ _
              by_cases h2 : r ∣ d₂ <;> simp [h1, h2] <;> ring
            · rw [if_neg h1, mul_zero]
              apply Finset.sum_eq_zero; intro d₂ _; simp [h1]
    have hpull : ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ * ((X : ℝ) * hfun (Nat.lcm d₁ d₂)) =
        (X : ℝ) * ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ * hfun (Nat.lcm d₁ d₂) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro d₁ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro d₂ _; ring
    rw [hpull, hdiag]
    have hval : ∑ r ∈ D, selbergPhi m r * (∑ d ∈ D.filter (fun d => r ∣ d), lam d * hfun d) ^ 2 =
        1 / selbergS m Q z := by
      have hterm : ∀ r ∈ D,
          selbergPhi m r * (∑ d ∈ D.filter (fun d => r ∣ d), lam d * hfun d) ^ 2 =
            ((1 : ℝ) / selbergPhi m r) / (selbergS m Q z) ^ 2 := by
        intro r hr
        rw [hinv r hr]
        dsimp [u]
        have hφne : selbergPhi m r ≠ 0 := (selbergPhi_pos hm (hD_prime_gt r hr)).ne'
        have hμ2 : μ r ^ 2 = 1 := by rw [sq, hμ_sq]
        rw [div_pow, hμ2]
        field_simp [hφne, hS_pos.ne']
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
      change selbergS m Q z / (selbergS m Q z) ^ 2 = 1 / selbergS m Q z
      rw [sq, div_mul_eq_div_div, div_self hS_pos.ne']
    rw [hval]
    ring
  -- Error term is at most z ^ 4
  have herr_le :
      |∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ *
          ((((Finset.range X).filter (fun a => Nat.lcm d₁ d₂ ∣ P a)).card : ℝ) -
            (X : ℝ) * hfun (Nat.lcm d₁ d₂))| ≤ (z : ℝ) ^ 4 := by
    have htri : ∀ d₁ ∈ D, ∀ d₂ ∈ D,
        |lam d₁ * lam d₂ *
          ((((Finset.range X).filter (fun a => Nat.lcm d₁ d₂ ∣ P a)).card : ℝ) -
            (X : ℝ) * hfun (Nat.lcm d₁ d₂))| ≤ (z : ℝ) ^ 2 := by
      intro d₁ hd₁ d₂ hd₂
      have ⟨_, hz1, hsq1, hcop1⟩ := hD_prop d₁ hd₁
      have ⟨_, hz2, hsq2, hcop2⟩ := hD_prop d₂ hd₂
      let ℓ := Nat.lcm d₁ d₂
      have hsq_l : Squarefree ℓ := squarefree_lcm hsq1 hsq2
      have hcop_l : ℓ.Coprime Q := by
        have hdvd : ℓ ∣ d₁ * d₂ := Nat.lcm_dvd (dvd_mul_right d₁ d₂) (dvd_mul_left d₂ d₁)
        exact (hcop1.mul_left hcop2).coprime_dvd_left hdvd
      have hl_pos : 0 < ℓ := Nat.pos_of_ne_zero hsq_l.ne_zero
      have hw := residue_count_squarefree h hdist hbound ℓ hsq_l hcop_l
      have happ := count_range_approx (X := X) hl_pos P (fun a b hab => prod_shift_dvd_mod h hab)
      dsimp only at happ
      rw [hw] at happ
      have hh_eq : (((m ^ ℓ.primeFactors.card : ℕ) : ℝ) / (ℓ : ℝ)) = hfun ℓ := by
        simp [hfun]
      rw [hh_eq] at happ
      have hω_le_l : m ^ ℓ.primeFactors.card ≤ ℓ := by
        conv_rhs => rw [← prod_primeFactors_eq_of_squarefree hsq_l]
        calc m ^ ℓ.primeFactors.card = ∏ _p ∈ ℓ.primeFactors, m := by simp
          _ ≤ ∏ p ∈ ℓ.primeFactors, p := by
            apply Finset.prod_le_prod'
            intro p hp
            have hpr := Nat.prime_of_mem_primeFactors hp
            have hpd := Nat.dvd_of_mem_primeFactors hp
            have hMlt : M < p := by
              by_contra hle; push Not at hle
              have h1 := Nat.dvd_gcd hpd (Nat.dvd_factorial hpr.pos hle)
              rw [hcop_l.gcd_eq_one] at h1
              exact hpr.ne_one (Nat.dvd_one.mp h1)
            omega
      have hl_le_z2 : ℓ ≤ z ^ 2 := by
        have h1 : ℓ ≤ d₁ * d₂ := Nat.le_of_dvd (by positivity)
          (Nat.lcm_dvd (dvd_mul_right d₁ d₂) (dvd_mul_left d₂ d₁))
        calc ℓ ≤ d₁ * d₂ := h1
          _ ≤ z * z := Nat.mul_le_mul hz1 hz2
          _ = z ^ 2 := by ring
      have hω_le_z2R : ((m ^ ℓ.primeFactors.card : ℕ) : ℝ) ≤ (z : ℝ) ^ 2 := by
        exact_mod_cast hω_le_l.trans hl_le_z2
      rw [abs_mul, abs_mul]
      have h1 := hlam_abs d₁ hd₁
      have h2 := hlam_abs d₂ hd₂
      have hprod1 : |lam d₁| * |lam d₂| ≤ 1 := by
        calc |lam d₁| * |lam d₂| ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      calc |lam d₁| * |lam d₂| *
              |(((Finset.range X).filter (fun a => ℓ ∣ P a)).card : ℝ) - (X : ℝ) * hfun ℓ|
          ≤ 1 * ((m ^ ℓ.primeFactors.card : ℕ) : ℝ) :=
            mul_le_mul hprod1 happ (abs_nonneg _) zero_le_one
        _ ≤ (z : ℝ) ^ 2 := by linarith
    have hD_card : D.card ≤ z := by
      have : D.card ≤ (Finset.Icc 1 z).card := Finset.card_le_card (Finset.filter_subset _ _)
      simpa using this
    calc |∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ *
            ((((Finset.range X).filter (fun a => Nat.lcm d₁ d₂ ∣ P a)).card : ℝ) -
              (X : ℝ) * hfun (Nat.lcm d₁ d₂))|
        ≤ ∑ d₁ ∈ D, |∑ d₂ ∈ D, lam d₁ * lam d₂ *
            ((((Finset.range X).filter (fun a => Nat.lcm d₁ d₂ ∣ P a)).card : ℝ) -
              (X : ℝ) * hfun (Nat.lcm d₁ d₂))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d₁ ∈ D, ∑ d₂ ∈ D, |lam d₁ * lam d₂ *
            ((((Finset.range X).filter (fun a => Nat.lcm d₁ d₂ ∣ P a)).card : ℝ) -
              (X : ℝ) * hfun (Nat.lcm d₁ d₂))| :=
          Finset.sum_le_sum (fun d₁ _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _d₁ ∈ D, ∑ _d₂ ∈ D, (z : ℝ) ^ 2 :=
          Finset.sum_le_sum (fun d₁ hd₁ => Finset.sum_le_sum (fun d₂ hd₂ => htri d₁ hd₁ d₂ hd₂))
      _ = (D.card : ℝ) * ((D.card : ℝ) * (z : ℝ) ^ 2) := by simp
      _ ≤ (z : ℝ) * ((z : ℝ) * (z : ℝ) ^ 2) := by
          have hzR : (D.card : ℝ) ≤ (z : ℝ) := by exact_mod_cast hD_card
          have h0 : (0 : ℝ) ≤ (D.card : ℝ) := Nat.cast_nonneg _
          have hz0 : (0 : ℝ) ≤ (z : ℝ) := Nat.cast_nonneg _
          exact mul_le_mul hzR (mul_le_mul_of_nonneg_right hzR (sq_nonneg _))
            (mul_nonneg h0 (sq_nonneg _)) hz0
      _ = (z : ℝ) ^ 4 := by ring
  have hdiff :
      (∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ *
        (((Finset.range X).filter (fun a => Nat.lcm d₁ d₂ ∣ P a)).card : ℝ)) -
      (∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ * ((X : ℝ) * hfun (Nat.lcm d₁ d₂))) =
      ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ *
        ((((Finset.range X).filter (fun a => Nat.lcm d₁ d₂ ∣ P a)).card : ℝ) -
          (X : ℝ) * hfun (Nat.lcm d₁ d₂)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro d₁ _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro d₂ _; ring
  have hle_abs := le_abs_self (∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ *
    ((((Finset.range X).filter (fun a => Nat.lcm d₁ d₂ ∣ P a)).card : ℝ) -
      (X : ℝ) * hfun (Nat.lcm d₁ d₂)))
  change (Target.card : ℝ) ≤ (z + 1 : ℝ) + (X : ℝ) / selbergS m Q z + (z : ℝ) ^ 4
  linarith [htarget_le, hexpand, hmain_eq, hdiff, herr_le, hle_abs]

private lemma selbergS_ge_coprime_pow {m M z y : ℕ} (hmM : m ≤ M) (hy_pow_le : y ^ m ≤ z) :
    (∑ t ∈ (Finset.Icc 1 y).filter (fun t => t.Coprime M.factorial), (1 : ℝ) / (t : ℝ)) ^ m ≤
      selbergS m M.factorial z := by
  classical
  let Q := M.factorial
  let D := (Finset.Icc 1 z).filter (fun d => Squarefree d ∧ d.Coprime Q)
  let Cy := (Finset.Icc 1 y).filter (fun t => t.Coprime Q)
  let Cz := (Finset.Icc 1 z).filter (fun n => n.Coprime Q)
  have hD_prime_gt : ∀ d ∈ D, ∀ p ∈ d.primeFactors, m < p := by
    intro d hd p hp
    have hcop := (Finset.mem_filter.mp hd).2.2
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hMlt : M < p := by
      by_contra hle; push Not at hle
      have h1 := Nat.dvd_gcd hpd (Nat.dvd_factorial hpr.pos hle)
      rw [hcop.gcd_eq_one] at h1
      exact hpr.ne_one (Nat.dvd_one.mp h1)
    omega
  have hstep1 :
      (∑ t ∈ Cy, (1 : ℝ) / (t : ℝ)) ^ m ≤ ∑ n ∈ Cz, ((m : ℝ) ^ bigOmega n) / (n : ℝ) := by
    rw [Finset.sum_pow']
    let Tset : Finset (Fin m → ℕ) := Fintype.piFinset (fun _ : Fin m => Cy)
    have hprod_mem : ∀ u ∈ Tset, (∏ r : Fin m, u r) ∈ Cz := by
      intro u hu
      rw [Fintype.mem_piFinset] at hu
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · exact Finset.one_le_prod' (fun r _ => (Finset.mem_Icc.mp (Finset.mem_filter.mp (hu r)).1).1)
      · calc ∏ r : Fin m, u r ≤ ∏ _r : Fin m, y :=
              Finset.prod_le_prod' (fun r _ => (Finset.mem_Icc.mp (Finset.mem_filter.mp (hu r)).1).2)
          _ = y ^ m := by simp
          _ ≤ z := hy_pow_le
      · exact Nat.Coprime.prod_left (fun r _ => (Finset.mem_filter.mp (hu r)).2)
    have hfib : ∑ u ∈ Tset, ∏ r : Fin m, (1 : ℝ) / (u r : ℝ) =
        ∑ n ∈ Cz, ∑ u ∈ Tset.filter (fun u => ∏ r : Fin m, u r = n),
          (1 : ℝ) / (n : ℝ) := by
      rw [← Finset.sum_fiberwise_of_maps_to hprod_mem]
      apply Finset.sum_congr rfl
      intro n _
      apply Finset.sum_congr rfl
      intro u hu
      have heq : ∏ r : Fin m, u r = n := (Finset.mem_filter.mp hu).2
      rw [Finset.prod_div_distrib, Finset.prod_const_one, ← Nat.cast_prod, heq]
    change ∑ u ∈ Tset, ∏ r : Fin m, (1 : ℝ) / (u r : ℝ) ≤ _
    rw [hfib]
    apply Finset.sum_le_sum
    intro n hn
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    have hcard := card_prod_tuples_le m n hn1 (Tset.filter (fun u => ∏ r : Fin m, u r = n))
      (fun u hu => (Finset.mem_filter.mp hu).2)
    exact_mod_cast hcard
  have hstep2 : ∑ n ∈ Cz, ((m : ℝ) ^ bigOmega n) / (n : ℝ) ≤ selbergS m Q z := by
    have hrad_mem : ∀ n ∈ Cz, (∏ p ∈ n.primeFactors, p) ∈ D := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      have hpos_rad : 1 ≤ ∏ p ∈ n.primeFactors, p :=
        Finset.one_le_prod' (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
      have hdvd_n : (∏ p ∈ n.primeFactors, p) ∣ n := Nat.prod_primeFactors_dvd n
      have hle_z : ∏ p ∈ n.primeFactors, p ≤ z := (Nat.le_of_dvd (by omega) hdvd_n).trans hn.1.2
      have hsq_rad : Squarefree (∏ p ∈ n.primeFactors, p) := by
        rw [Nat.squarefree_iff_prime_squarefree]
        intro p hp hpp
        have hfac : (∏ q ∈ n.primeFactors, q).factorization p ≤ 1 := by
          rw [Nat.factorization_prod (fun q hq => (Nat.prime_of_mem_primeFactors hq).ne_zero)]
          simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
          have : ∀ q ∈ n.primeFactors, q.factorization p = if p = q then 1 else 0 := by
            intro q hq
            have hqp := Nat.prime_of_mem_primeFactors hq
            by_cases hqe : p = q
            · subst hqe; simp [hp.factorization_self]
            · simp [hqe, Nat.factorization_eq_zero_of_not_dvd (fun hdvd =>
                hqe ((Nat.prime_dvd_prime_iff_eq hp hqp).mp hdvd))]
          rw [Finset.sum_congr rfl this, Finset.sum_ite_eq]
          split_ifs <;> omega
        have h2 : 2 ≤ (∏ q ∈ n.primeFactors, q).factorization p := by
          rw [← pow_two] at hpp
          exact (hp.pow_dvd_iff_le_factorization (by omega)).mp hpp
        omega
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hpos_rad, hle_z⟩, hsq_rad, hn.2.coprime_dvd_left hdvd_n⟩
    rw [← Finset.sum_fiberwise_of_maps_to hrad_mem]
    change ∑ d ∈ D, _ ≤ ∑ d ∈ D, (1 : ℝ) / selbergPhi m d
    apply Finset.sum_le_sum
    intro d hd
    have hsub_fib : Cz.filter (fun n => ∏ p ∈ n.primeFactors, p = d) ⊆
        (Finset.Icc 1 z).filter (fun n => ∏ p ∈ n.primeFactors, p = d) := by
      intro n hn
      rw [Finset.mem_filter] at hn ⊢
      exact ⟨(Finset.mem_filter.mp hn.1).1, hn.2⟩
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => ((m : ℝ) ^ bigOmega n) / (n : ℝ))
      hsub_fib (fun n _ _ => div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _))
    have h2 := rad_fiber_sum_le (m := m) (z := z) (hD_prime_gt d hd)
    have h3 : ∏ p ∈ d.primeFactors, ((m : ℝ) / ((p : ℝ) - (m : ℝ))) = (1 : ℝ) / selbergPhi m d := by
      unfold selbergPhi
      rw [one_div, ← Finset.prod_inv_distrib]
      apply Finset.prod_congr rfl
      intro p _
      rw [inv_div]
    exact h1.trans (h2.trans h3.le)
  exact hstep1.trans hstep2

/- Part 6: Final assembly for `Erdos141.erdos_141.R2.H2` -/

theorem solve : OMA.R_Erdos141_erdos_141_R2.H2 := by
  classical
  intro k hk j hj hndvd
  let m := k + 1
  have hm4 : 4 ≤ m := by omega
  have hm_pos : 0 < m := by omega
  let h : Fin m → ℕ := fun r =>
    if hr : r.1 < k then r.1 * k.factorial else j
  have hdist : Function.Injective h := by
    intro r₁ r₂ heq
    dsimp [h] at heq
    split_ifs at heq with h1 h2 h2
    · exact Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos k) heq)
    · exact False.elim (hndvd ⟨r₁.1, by rw [← heq, mul_comm]⟩)
    · exact False.elim (hndvd ⟨r₂.1, by rw [heq, mul_comm]⟩)
    · exact Fin.ext (by omega)
  let M := (k - 1) * k.factorial + 1
  have hbound : ∀ r : Fin m, h r < M := by
    intro r
    dsimp [h, M]
    split_ifs with hr
    · have : r.1 ≤ k - 1 := by omega
      have := Nat.mul_le_mul_right k.factorial this
      omega
    · omega
  have hm_le_M : m ≤ M := by
    have hkf : 6 ≤ k.factorial :=
      le_trans (by decide : 6 ≤ Nat.factorial 3) (Nat.factorial_le (by omega))
    have hk1 : 2 ≤ k - 1 := by omega
    have hmul : 2 * k ≤ (k - 1) * k.factorial := by
      calc 2 * k ≤ 2 * k.factorial := Nat.mul_le_mul_left 2 (Nat.self_le_factorial k)
        _ ≤ (k - 1) * k.factorial := Nat.mul_le_mul_right _ hk1
    omega
  let Q := M.factorial
  have hQ_pos : 0 < Q := Nat.factorial_pos M
  let C : ℝ := ((16 * m * Q : ℕ) : ℝ) ^ m + 1
  let N : ℕ := max (max 256 ((4 * Q) ^ (16 * m) + 1)) ((2 * (4 * m) ^ m) ^ 4 + 1)
  refine ⟨C, N, ?_⟩
  intro X hXN
  let z₁ := Nat.sqrt X
  let z₂ := Nat.sqrt z₁
  let z := Nat.sqrt z₂
  have hz8_le : z ^ 8 ≤ X := by
    have h1 : z ^ 2 ≤ z₂ := by simpa [pow_two] using Nat.sqrt_le z₂
    have h2 : z₂ ^ 2 ≤ z₁ := by simpa [pow_two] using Nat.sqrt_le z₁
    have h3 : z₁ ^ 2 ≤ X := by simpa [pow_two] using Nat.sqrt_le X
    have h4 : z ^ 4 ≤ z₁ := by
      calc z ^ 4 = (z ^ 2) ^ 2 := by ring
        _ ≤ z₂ ^ 2 := Nat.pow_le_pow_left h1 2
        _ ≤ z₁ := h2
    calc z ^ 8 = (z ^ 4) ^ 2 := by ring
      _ ≤ z₁ ^ 2 := Nat.pow_le_pow_left h4 2
      _ ≤ X := h3
  have hX_lt_z8 : X < (z + 1) ^ 8 := by
    have h1 : z₂ < (z + 1) ^ 2 := by simpa [pow_two] using Nat.lt_succ_sqrt z₂
    have h2 : z₁ < (z₂ + 1) ^ 2 := by simpa [pow_two] using Nat.lt_succ_sqrt z₁
    have h3 : X < (z₁ + 1) ^ 2 := by simpa [pow_two] using Nat.lt_succ_sqrt X
    have h4 : z₁ + 1 ≤ (z + 1) ^ 4 := by
      have : z₁ < ((z + 1) ^ 2) ^ 2 := lt_of_lt_of_le h2 (Nat.pow_le_pow_left h1 2)
      have hring : ((z + 1) ^ 2) ^ 2 = (z + 1) ^ 4 := by ring
      omega
    calc X < (z₁ + 1) ^ 2 := h3
      _ ≤ ((z + 1) ^ 4) ^ 2 := Nat.pow_le_pow_left h4 2
      _ = (z + 1) ^ 8 := by ring
  have hX256 : 256 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hXN
  have hz2 : 2 ≤ z := by
    by_contra hlt
    have : z + 1 ≤ 2 := by omega
    have : (z + 1) ^ 8 ≤ 2 ^ 8 := Nat.pow_le_pow_left this 8
    omega
  have hfilter_eq :
      (Finset.range X).filter (fun a => (∀ i < k, (a + i * k.factorial).Prime) ∧ (a + j).Prime) =
      (Finset.range X).filter (fun a => ∀ r : Fin m, (a + h r).Prime) := by
    ext a
    simp only [Finset.mem_filter]
    constructor
    · intro ⟨ha, h1, h2⟩
      refine ⟨ha, fun r => ?_⟩
      dsimp [h]
      split_ifs with hr
      · exact h1 r.1 hr
      · exact h2
    · intro ⟨ha, hall⟩
      refine ⟨ha, fun i hi => ?_, ?_⟩
      · simpa [h, hi] using hall ⟨i, by omega⟩
      · simpa [h] using hall ⟨k, by omega⟩
  rw [hfilter_eq]
  have hcomb := selberg_sieve_upper (X := X) (z := z) hm_pos hm_le_M hz2 h hdist hbound
  -- Lower bound selbergS m Q z ≥ (log X / (16 m Q))^m
  let y : ℕ := Nat.floor ((z : ℝ) ^ ((1 : ℝ) / (m : ℝ)))
  have hy_pow_le : y ^ m ≤ z := by
    have hz0 : (0 : ℝ) ≤ (z : ℝ) := Nat.cast_nonneg _
    have h1 : (y : ℝ) ≤ (z : ℝ) ^ ((1 : ℝ) / (m : ℝ)) := Nat.floor_le (by positivity)
    have h2 : (y : ℝ) ^ m ≤ ((z : ℝ) ^ ((1 : ℝ) / (m : ℝ))) ^ m :=
      pow_le_pow_left₀ (by positivity) h1 m
    rw [← Real.rpow_natCast ((z : ℝ) ^ _), ← Real.rpow_mul hz0,
        one_div_mul_cancel (by positivity : (m : ℝ) ≠ 0), Real.rpow_one] at h2
    exact_mod_cast h2
  have hz_lt_ypow : (z : ℝ) < ((y : ℝ) + 1) ^ m := by
    have hz0 : (0 : ℝ) ≤ (z : ℝ) := Nat.cast_nonneg _
    have h1 : (z : ℝ) ^ ((1 : ℝ) / (m : ℝ)) < (y : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : ((z : ℝ) ^ ((1 : ℝ) / (m : ℝ))) ^ m < ((y : ℝ) + 1) ^ m :=
      pow_lt_pow_left₀ h1 (by positivity) hm_pos.ne'
    rw [← Real.rpow_natCast ((z : ℝ) ^ _), ← Real.rpow_mul hz0,
        one_div_mul_cancel (by positivity : (m : ℝ) ≠ 0), Real.rpow_one] at h2
    exact h2
  have hX_bigQ : ((4 * Q : ℕ) : ℝ) ^ (16 * m) ≤ (X : ℝ) := by
    have : (4 * Q) ^ (16 * m) ≤ X :=
      le_trans (le_trans (Nat.le_succ _) (le_max_right _ _))
        (le_trans (le_max_left _ _) hXN)
    exact_mod_cast this
  have hX_posR : (0 : ℝ) < (X : ℝ) := by positivity
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hLQ_ge : (X : ℝ) ^ ((1 : ℝ) / ((16 * m : ℕ) : ℝ)) ≤ ((y / Q : ℕ) : ℝ) + 1 := by
    have h2z : (X : ℝ) < ((2 : ℝ) * (z : ℝ)) ^ 8 := by
      have hlt : (X : ℝ) < ((z : ℝ) + 1) ^ 8 := by exact_mod_cast hX_lt_z8
      have hle : (z : ℝ) + 1 ≤ 2 * (z : ℝ) := by
        have : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz2
        linarith
      exact lt_of_lt_of_le hlt (pow_le_pow_left₀ (by positivity) hle 8)
    have hyp : (y : ℝ) + 1 ≤ 2 * (Q : ℝ) * (((y / Q : ℕ) : ℝ) + 1) := by
      have hnat : y + 1 ≤ Q * (y / Q + 1) := by
        have := Nat.lt_mul_div_succ y hQ_pos
        nlinarith
      have hR : (y : ℝ) + 1 ≤ (Q : ℝ) * (((y / Q : ℕ) : ℝ) + 1) := by exact_mod_cast hnat
      have h0 : 0 ≤ (Q : ℝ) * (((y / Q : ℕ) : ℝ) + 1) := by positivity
      linarith
    have hchain : (X : ℝ) ≤ ((4 * (Q : ℝ)) * (((y / Q : ℕ) : ℝ) + 1)) ^ (8 * m) := by
      have h1 : (2 : ℝ) * (z : ℝ) ≤ 2 * ((y : ℝ) + 1) ^ m := by linarith
      have h2 : (2 : ℝ) * ((y : ℝ) + 1) ^ m ≤ (2 * ((y : ℝ) + 1)) ^ m := by
        rw [mul_pow]
        have h2m : (2 : ℝ) ≤ (2 : ℝ) ^ m := by
          have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
          simpa using this
        exact mul_le_mul_of_nonneg_right h2m (by positivity)
      have h3 : (2 : ℝ) * ((y : ℝ) + 1) ≤ 4 * (Q : ℝ) * (((y / Q : ℕ) : ℝ) + 1) := by linarith
      have h4 : (2 * (z : ℝ)) ^ 8 ≤ (4 * (Q : ℝ) * (((y / Q : ℕ) : ℝ) + 1)) ^ (8 * m) := by
        calc (2 * (z : ℝ)) ^ 8 ≤ ((2 * ((y : ℝ) + 1)) ^ m) ^ 8 :=
              pow_le_pow_left₀ (by positivity) (h1.trans h2) 8
          _ = (2 * ((y : ℝ) + 1)) ^ (8 * m) := by rw [← pow_mul, mul_comm m 8]
          _ ≤ (4 * (Q : ℝ) * (((y / Q : ℕ) : ℝ) + 1)) ^ (8 * m) :=
              pow_le_pow_left₀ (by positivity) h3 (8 * m)
      exact h2z.le.trans h4
    have hpow : (X : ℝ) ^ (2 : ℕ) ≤
        ((4 * (Q : ℝ)) ^ (16 * m)) * ((((y / Q : ℕ) : ℝ) + 1) ^ (16 * m)) := by
      have := pow_le_pow_left₀ (by positivity) hchain 2
      rw [← pow_mul, mul_pow] at this
      have h16 : 8 * m * 2 = 16 * m := by ring
      rw [h16] at this
      exact this
    have hX16 : (X : ℝ) ≤ (((y / Q : ℕ) : ℝ) + 1) ^ (16 * m) := by
      have hQ16 : ((4 * (Q : ℝ)) ^ (16 * m)) ≤ (X : ℝ) := by simpa using hX_bigQ
      have hprod : (X : ℝ) * (X : ℝ) ≤ (X : ℝ) * (((y / Q : ℕ) : ℝ) + 1) ^ (16 * m) := by
        calc (X : ℝ) * (X : ℝ) = (X : ℝ) ^ (2 : ℕ) := by ring
          _ ≤ ((4 * (Q : ℝ)) ^ (16 * m)) * ((((y / Q : ℕ) : ℝ) + 1) ^ (16 * m)) := hpow
          _ ≤ (X : ℝ) * (((y / Q : ℕ) : ℝ) + 1) ^ (16 * m) :=
            mul_le_mul_of_nonneg_right hQ16 (by positivity)
      exact le_of_mul_le_mul_left hprod hX_posR
    have hrpow := Real.rpow_le_rpow (by positivity) hX16
      (show (0 : ℝ) ≤ 1 / ((16 * m : ℕ) : ℝ) by positivity)
    rw [← Real.rpow_natCast (((y / Q : ℕ) : ℝ) + 1), ← Real.rpow_mul (by positivity),
        mul_one_div_cancel (by positivity : ((16 * m : ℕ) : ℝ) ≠ 0), Real.rpow_one] at hrpow
    exact hrpow
  have hlogLQ : Real.log (X : ℝ) / ((16 * m : ℕ) : ℝ) ≤ Real.log (((y / Q : ℕ) : ℝ) + 1) := by
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos hX_posR _) hLQ_ge
    rw [Real.log_rpow hX_posR] at h1
    have hdiv_eq : (1 : ℝ) / ((16 * m : ℕ) : ℝ) * Real.log (X : ℝ) =
        Real.log (X : ℝ) / ((16 * m : ℕ) : ℝ) := by ring
    linarith
  have hS_lower : (Real.log (X : ℝ) / ((16 * m * Q : ℕ) : ℝ)) ^ m ≤ selbergS m Q z := by
    have h1 := coprime_harmonic_lower (y := y) hQ_pos
    have h2 : Real.log (X : ℝ) / ((16 * m * Q : ℕ) : ℝ) ≤
        Real.log (((y / Q : ℕ) : ℝ) + 1) / (Q : ℝ) := by
      have hQposR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_pos
      have hcast : ((16 * m * Q : ℕ) : ℝ) = ((16 * m : ℕ) : ℝ) * (Q : ℝ) := by push_cast; ring
      rw [hcast, ← div_div]
      exact div_le_div_of_nonneg_right hlogLQ hQposR.le
    have h3 : (Real.log (X : ℝ) / ((16 * m * Q : ℕ) : ℝ)) ^ m ≤
        (∑ t ∈ (Finset.Icc 1 y).filter (fun t => t.Coprime Q), (1 : ℝ) / (t : ℝ)) ^ m :=
      pow_le_pow_left₀ (by positivity) (h2.trans h1) m
    exact h3.trans (selbergS_ge_coprime_pow hm_le_M hy_pow_le)
  have hmain_bound : (X : ℝ) / selbergS m Q z ≤
      ((16 * m * Q : ℕ) : ℝ) ^ m * (X : ℝ) / (Real.log (X : ℝ)) ^ m := by
    have hpos_lhs : 0 < (Real.log (X : ℝ) / ((16 * m * Q : ℕ) : ℝ)) ^ m := by positivity
    have h1 : (X : ℝ) / selbergS m Q z ≤
        (X : ℝ) / (Real.log (X : ℝ) / ((16 * m * Q : ℕ) : ℝ)) ^ m :=
      div_le_div_of_nonneg_left (by positivity) hpos_lhs hS_lower
    rw [div_pow, div_div_eq_mul_div, mul_comm (X : ℝ)] at h1
    exact h1
  have herr_bound : (z + 1 : ℝ) + (z : ℝ) ^ 4 ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ m := by
    have hzR2 : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz2
    have hzz : (z + 1 : ℝ) + (z : ℝ) ^ 4 ≤ 2 * (z : ℝ) ^ 4 := by
      have hz2_ge : (z : ℝ) + 1 ≤ (z : ℝ) ^ 2 := by nlinarith
      have hz4_ge : (z : ℝ) ^ 2 ≤ (z : ℝ) ^ 4 := by
        have h4 : (4 : ℝ) ≤ (z : ℝ) ^ 2 := by nlinarith
        nlinarith [show (z : ℝ) ^ 4 = (z : ℝ) ^ 2 * (z : ℝ) ^ 2 by ring]
      linarith
    have hlog_pow : (Real.log (X : ℝ)) ^ m ≤ ((4 * m : ℕ) : ℝ) ^ m * (X : ℝ) ^ ((1 : ℝ) / 4) := by
      have hlog1 : Real.log (X : ℝ) ≤ ((4 * m : ℕ) : ℝ) * (X : ℝ) ^ ((1 : ℝ) / ((4 * m : ℕ) : ℝ)) := by
        have hr := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX_posR ((1 : ℝ) / ((4 * m : ℕ) : ℝ)))
        rw [Real.log_rpow hX_posR] at hr
        have hm4pos : (0 : ℝ) < ((4 * m : ℕ) : ℝ) := by positivity
        have hmul := mul_le_mul_of_nonneg_left hr hm4pos.le
        have hcan : ((4 * m : ℕ) : ℝ) * (1 / ((4 * m : ℕ) : ℝ) * Real.log (X : ℝ)) = Real.log (X : ℝ) := by
          field_simp [hm4pos.ne']
        have hsub : ((4 * m : ℕ) : ℝ) * ((X : ℝ) ^ ((1 : ℝ) / ((4 * m : ℕ) : ℝ)) - 1) ≤
            ((4 * m : ℕ) : ℝ) * (X : ℝ) ^ ((1 : ℝ) / ((4 * m : ℕ) : ℝ)) := by nlinarith
        linarith
      have hpow := pow_le_pow_left₀ hlogX_pos.le hlog1 m
      rw [mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ _), ← Real.rpow_mul hX_posR.le] at hpow
      have hexp : (1 : ℝ) / ((4 * m : ℕ) : ℝ) * (m : ℝ) = (1 : ℝ) / 4 := by
        push_cast; field_simp [show (m : ℝ) ≠ 0 by positivity]
      rw [hexp] at hpow
      exact hpow
    have hz4_le : (z : ℝ) ^ 4 ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by
      have h8 : ((z : ℝ) ^ 4) ^ 2 ≤ (X : ℝ) := by
        have h8R : (z : ℝ) ^ 8 ≤ (X : ℝ) := by exact_mod_cast hz8_le
        linarith [show ((z : ℝ) ^ 4) ^ 2 = (z : ℝ) ^ 8 by ring]
      have h2 := Real.rpow_le_rpow (by positivity) h8 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      rw [← Real.rpow_natCast ((z : ℝ) ^ 4), ← Real.rpow_mul (by positivity)] at h2
      norm_num at h2
      exact h2
    have hXbigE : (2 * ((4 * m : ℕ) : ℝ) ^ m) ^ 4 ≤ (X : ℝ) := by
      have : (2 * (4 * m) ^ m) ^ 4 ≤ X :=
        le_trans (le_trans (Nat.le_succ _) (le_max_right _ _)) hXN
      exact_mod_cast this
    have hE_le : 2 * ((4 * m : ℕ) : ℝ) ^ m ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by
      have h1 := Real.rpow_le_rpow (by positivity) hXbigE (show (0 : ℝ) ≤ 1 / 4 by norm_num)
      rw [← Real.rpow_natCast (2 * _), ← Real.rpow_mul (by positivity)] at h1
      norm_num at h1
      simpa [Nat.cast_mul, Nat.cast_ofNat] using h1
    rw [le_div_iff₀ (pow_pos hlogX_pos m)]
    calc ((z + 1 : ℝ) + (z : ℝ) ^ 4) * (Real.log (X : ℝ)) ^ m
        ≤ (2 * (z : ℝ) ^ 4) * (((4 * m : ℕ) : ℝ) ^ m * (X : ℝ) ^ ((1 : ℝ) / 4)) :=
          mul_le_mul hzz hlog_pow (by positivity) (by positivity)
      _ = (2 * ((4 * m : ℕ) : ℝ) ^ m) * ((z : ℝ) ^ 4 * (X : ℝ) ^ ((1 : ℝ) / 4)) := by ring
      _ ≤ (X : ℝ) ^ ((1 : ℝ) / 4) * ((X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((1 : ℝ) / 4)) :=
          mul_le_mul hE_le (mul_le_mul_of_nonneg_right hz4_le (by positivity))
            (by positivity) (by positivity)
      _ = (X : ℝ) := by
          rw [← Real.rpow_add hX_posR, ← Real.rpow_add hX_posR]
          norm_num
  have hCeq : C * (X : ℝ) / (Real.log (X : ℝ)) ^ m =
      ((16 * m * Q : ℕ) : ℝ) ^ m * (X : ℝ) / (Real.log (X : ℝ)) ^ m +
      (X : ℝ) / (Real.log (X : ℝ)) ^ m := by
    dsimp [C]; ring
  linarith [hcomb, hmain_bound, herr_bound, hCeq]

end OMA.P_Erdos141_erdos_141_R2_H2

theorem OMA.solution : OMA.R_Erdos141_erdos_141_R2.H2 :=
  OMA.P_Erdos141_erdos_141_R2_H2.solve
