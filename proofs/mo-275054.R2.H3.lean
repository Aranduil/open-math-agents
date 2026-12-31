import OMAReductions.R_mo_275054_R2

open scoped Classical commutatorElement Pointwise
open Subgroup Finset

namespace OMA.P_mo_275054_R2_H3

abbrev normSub {G : Type*} [Group G] (K : Subgroup G) : Subgroup G := Subgroup.normalizer (K : Set G)

/- Section 1: Elementary arithmetic, primeFactors, coprime action, and Hall subgroups -/

lemma primeFactors_card_le_of_dvd {a b : ℕ} (hb : b ≠ 0) (hab : a ∣ b) :
    a.primeFactors.card ≤ b.primeFactors.card :=
  Finset.card_le_card (Nat.primeFactors_mono hab hb)

lemma card_primes_le_two_mul (n : ℕ) (hn : 1 ≤ n) :
    ((Finset.Icc 1 (2 * n)).filter Nat.Prime).card ≤ n := by
  let S := (Finset.Icc 1 (2 * n)).filter Nat.Prime
  let f : ℕ → Fin n := fun p =>
    if h2 : p = 2 then ⟨0, by omega⟩
    else if hp : p / 2 < n then ⟨p / 2, hp⟩
    else ⟨0, by omega⟩
  have hinj : Set.InjOn f (S : Set ℕ) := by
    intro a ha b hb hab
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha hb
    by_cases ha2 : a = 2 <;> by_cases hb2 : b = 2
    · exact ha2.trans hb2.symm
    · rcases hb.2.eq_two_or_odd with rfl | hodd
      · exact absurd rfl hb2
      · have h3 : 3 ≤ b := by have := hb.2.two_le; omega
        have hb_lt : b / 2 < n := by omega
        simp only [f, dif_pos ha2, dif_neg hb2, dif_pos hb_lt, Fin.mk.injEq] at hab
        omega
    · rcases ha.2.eq_two_or_odd with rfl | hodd
      · exact absurd rfl ha2
      · have h3 : 3 ≤ a := by have := ha.2.two_le; omega
        have ha_lt : a / 2 < n := by omega
        simp only [f, dif_neg ha2, dif_pos ha_lt, dif_pos hb2, Fin.mk.injEq] at hab
        omega
    · rcases ha.2.eq_two_or_odd with rfl | haodd
      · exact absurd rfl ha2
      · rcases hb.2.eq_two_or_odd with rfl | hbodd
        · exact absurd rfl hb2
        · have ha_lt : a / 2 < n := by omega
          have hb_lt : b / 2 < n := by omega
          simp only [f, dif_neg ha2, dif_pos ha_lt, dif_neg hb2, dif_pos hb_lt,
            Fin.mk.injEq] at hab
          omega
  calc S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = n := by simp

/-- Maximum number of distinct prime divisors of an element order in a finite group `G`. -/
noncomputable def maxOrderPrimes (G : Type*) [Group G] [Finite G] : ℕ :=
  let _ := Fintype.ofFinite G
  (Finset.univ.image (fun g : G => (orderOf g).primeFactors.card)).max'
    (Finset.image_nonempty.mpr Finset.univ_nonempty)

lemma orderOf_primeFactors_card_le_max (G : Type*) [Group G] [Finite G] (g : G) :
    (orderOf g).primeFactors.card ≤ maxOrderPrimes G := by
  let _ := Fintype.ofFinite G
  unfold maxOrderPrimes
  apply Finset.le_max'
  exact Finset.mem_image_of_mem _ (Finset.mem_univ g)

lemma exists_elem_maxOrderPrimes (G : Type*) [Group G] [Finite G] :
    ∃ g : G, (orderOf g).primeFactors.card = maxOrderPrimes G := by
  let _ := Fintype.ofFinite G
  unfold maxOrderPrimes
  have hmem := Finset.max'_mem
    (Finset.univ.image (fun g : G => (orderOf g).primeFactors.card))
    (Finset.image_nonempty.mpr Finset.univ_nonempty)
  rcases Finset.mem_image.mp hmem with ⟨g, _, hg⟩
  exact ⟨g, hg⟩

lemma maxOrderPrimes_mono_subgroup {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    maxOrderPrimes H ≤ maxOrderPrimes G := by
  obtain ⟨h, hh⟩ := exists_elem_maxOrderPrimes H
  rw [← hh, ← Subgroup.orderOf_coe h]
  exact orderOf_primeFactors_card_le_max G (h : G)

lemma exists_elem_order_prime {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (hpdvd : p ∣ Nat.card G) : ∃ g : G, orderOf g = p := by
  let _ := Fintype.ofFinite G
  have _ : Fact p.Prime := ⟨hp⟩
  rw [Nat.card_eq_fintype_card] at hpdvd
  exact exists_prime_orderOf_dvd_card p hpdvd

lemma card_eq_one_of_maxOrderPrimes_eq_zero (G : Type*) [Group G] [Finite G]
    (h0 : maxOrderPrimes G = 0) : Nat.card G = 1 := by
  by_contra hne
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
  obtain ⟨g, hg⟩ := exists_elem_order_prime hp hpdvd
  have hle := orderOf_primeFactors_card_le_max G g
  rw [hg, hp.primeFactors, Finset.card_singleton, h0] at hle
  omega

/-- Elementary abelian `p`-subgroup (nontrivial, abelian, exponent dividing `p`, `p` prime). -/
def IsElemAbelian {G : Type*} [Group G] (p : ℕ) (H : Subgroup G) : Prop :=
  p.Prime ∧ (∀ x ∈ H, ∀ y ∈ H, x * y = y * x) ∧ (∀ x ∈ H, x ^ p = 1) ∧ H ≠ ⊥

lemma IsElemAbelian.isPGroup {G : Type*} [Group G] {p : ℕ} {H : Subgroup G}
    (hH : IsElemAbelian p H) : IsPGroup p H := by
  intro x
  have hx : x ^ p = 1 := by
    ext
    simpa using hH.2.2.1 x.1 x.2
  exact ⟨1, by simpa using hx⟩

lemma IsElemAbelian.card_eq_pow {G : Type*} [Group G] [Finite G] {p : ℕ} {H : Subgroup G}
    (hH : IsElemAbelian p H) : ∃ d : ℕ, 1 ≤ d ∧ Nat.card H = p ^ d := by
  have _ : Fact p.Prime := ⟨hH.1⟩
  obtain ⟨d, hd⟩ := hH.isPGroup.exists_card_eq
  refine ⟨d, ?_, hd⟩
  by_contra hd0
  have hd' : d = 0 := by omega
  rw [hd', pow_zero] at hd
  exact hH.2.2.2 ((Subgroup.card_eq_one).mp hd)

lemma IsElemAbelian.primeFactors_eq {G : Type*} [Group G] [Finite G] {p : ℕ} {H : Subgroup G}
    (hH : IsElemAbelian p H) : (Nat.card H).primeFactors = {p} := by
  obtain ⟨d, hd, hcard⟩ := hH.card_eq_pow
  rw [hcard, Nat.primeFactors_pow p (by omega), hH.1.primeFactors]

lemma IsElemAbelian.coprime_of_ne {G : Type*} [Group G] [Finite G] {p q : ℕ}
    {H K : Subgroup G} (hH : IsElemAbelian p H) (hK : IsElemAbelian q K) (hne : p ≠ q) :
    Nat.Coprime (Nat.card H) (Nat.card K) := by
  obtain ⟨a, _, ha⟩ := hH.card_eq_pow
  obtain ⟨b, _, hb⟩ := hK.card_eq_pow
  rw [ha, hb]
  exact ((Nat.coprime_primes hH.1 hK.1).mpr hne).pow a b

lemma IsElemAbelian.inf_eq_bot_of_ne {G : Type*} [Group G] [Finite G] {p q : ℕ}
    {H K : Subgroup G} (hH : IsElemAbelian p H) (hK : IsElemAbelian q K) (hne : p ≠ q) :
    H ⊓ K = ⊥ := by
  have hcop := hH.coprime_of_ne hK hne
  have hd1 : Nat.card ↥(H ⊓ K : Subgroup G) ∣ Nat.card H :=
    Subgroup.card_dvd_of_le inf_le_left
  have hd2 : Nat.card ↥(H ⊓ K : Subgroup G) ∣ Nat.card K :=
    Subgroup.card_dvd_of_le inf_le_right
  have h1 : Nat.card ↥(H ⊓ K : Subgroup G) = 1 :=
    Nat.eq_one_of_dvd_coprimes hcop hd1 hd2
  exact (Subgroup.card_eq_one).mp h1

/-- If `H` normalizes `K` and their orders are coprime, then `|H ⊔ K| = |H| * |K|`. -/
lemma card_sup_of_normalizes_coprime {G : Type*} [Group G] [Finite G] {H K : Subgroup G}
    (hnorm : H ≤ normSub K) (hcop : Nat.Coprime (Nat.card H) (Nat.card K)) :
    Nat.card ↥(H ⊔ K : Subgroup G) = Nat.card H * Nat.card K := by
  have hinf : H ⊓ K = ⊥ := by
    have hd1 : Nat.card ↥(H ⊓ K : Subgroup G) ∣ Nat.card H := Subgroup.card_dvd_of_le inf_le_left
    have hd2 : Nat.card ↥(H ⊓ K : Subgroup G) ∣ Nat.card K := Subgroup.card_dvd_of_le inf_le_right
    exact (Subgroup.card_eq_one).mp (Nat.eq_one_of_dvd_coprimes hcop hd1 hd2)
  let HK : Subgroup G :=
    { carrier := {g | ∃ h ∈ H, ∃ k ∈ K, g = h * k}
      mul_mem' := by
        rintro _ _ ⟨h1, hh1, k1, hk1, rfl⟩ ⟨h2, hh2, k2, hk2, rfl⟩
        have hk1' : h2⁻¹ * k1 * h2 ∈ K := by
          have := (Subgroup.mem_normalizer_iff.mp (hnorm (H.inv_mem hh2)) k1).mp hk1
          simpa [mul_assoc] using this
        refine ⟨h1 * h2, H.mul_mem hh1 hh2, (h2⁻¹ * k1 * h2) * k2, K.mul_mem hk1' hk2, ?_⟩
        group
      one_mem' := ⟨1, H.one_mem, 1, K.one_mem, by simp⟩
      inv_mem' := by
        rintro _ ⟨h, hh, k, hk, rfl⟩
        have hk' : h * k⁻¹ * h⁻¹ ∈ K := (Subgroup.mem_normalizer_iff.mp (hnorm hh) k⁻¹).mp (K.inv_mem hk)
        refine ⟨h⁻¹, H.inv_mem hh, h * k⁻¹ * h⁻¹, hk', ?_⟩
        group }
  have hsup : H ⊔ K = HK := by
    apply le_antisymm
    · refine sup_le ?_ ?_
      · intro h hh; exact ⟨h, hh, 1, K.one_mem, by simp⟩
      · intro k hk; exact ⟨1, H.one_mem, k, hk, by simp⟩
    · rintro _ ⟨h, hh, k, hk, rfl⟩
      exact (H ⊔ K).mul_mem (Subgroup.mem_sup_left hh) (Subgroup.mem_sup_right hk)
  rw [hsup]
  let f : H × K → HK := fun p => ⟨p.1.1 * p.2.1, p.1.1, p.1.2, p.2.1, p.2.2, rfl⟩
  have hbij : Function.Bijective f := by
    constructor
    · rintro ⟨⟨h1, hh1⟩, ⟨k1, hk1⟩⟩ ⟨⟨h2, hh2⟩, ⟨k2, hk2⟩⟩ hfeq
      have heq : h1 * k1 = h2 * k2 := congrArg Subtype.val hfeq
      have hmem : h2⁻¹ * h1 ∈ H ⊓ K := by
        refine ⟨H.mul_mem (H.inv_mem hh2) hh1, ?_⟩
        have : h2⁻¹ * h1 = k2 * k1⁻¹ := by
          calc h2⁻¹ * h1 = h2⁻¹ * (h1 * k1) * k1⁻¹ := by group
            _ = h2⁻¹ * (h2 * k2) * k1⁻¹ := by rw [heq]
            _ = k2 * k1⁻¹ := by group
        rw [this]
        exact K.mul_mem hk2 (K.inv_mem hk1)
      rw [hinf, Subgroup.mem_bot] at hmem
      have hh : h1 = h2 := by
        calc h1 = h2 * (h2⁻¹ * h1) := by group
          _ = h2 * 1 := by rw [hmem]
          _ = h2 := mul_one h2
      subst hh
      have hk : k1 = k2 := mul_left_cancel heq
      subst hk
      rfl
    · rintro ⟨g, h, hh, k, hk, rfl⟩
      exact ⟨(⟨h, hh⟩, ⟨k, hk⟩), rfl⟩
  rw [← Nat.card_prod]
  exact (Nat.card_congr (Equiv.ofBijective f hbij)).symm

/-- Hall `π`-subgroup of a finite group `G`. -/
def IsHallPi {G : Type*} [Group G] (π : ℕ → Prop) (H : Subgroup G) : Prop :=
  (∀ p : ℕ, p.Prime → p ∣ Nat.card H → π p) ∧
  (∀ p : ℕ, p.Prime → p ∣ H.index → ¬ π p)

lemma IsHallPi.coprime {G : Type*} [Group G] [Finite G] {π : ℕ → Prop} {H : Subgroup G}
    (hH : IsHallPi π H) : Nat.Coprime (Nat.card H) H.index := by
  refine Nat.coprime_of_dvd' (fun p hp h1 h2 => ?_)
  exact False.elim ((hH.2 p hp h2) (hH.1 p hp h1))

/-- Every nontrivial finite solvable group has a minimal normal subgroup, which is
elementary abelian of prime power order. -/
lemma exists_min_normal_elemAbelian (G : Type) [Group G] [Finite G] [Group.IsSolvable G]
    (hG : 1 < Nat.card G) :
    ∃ (p : ℕ) (M : Subgroup G), M.Normal ∧ IsElemAbelian p M ∧
      ∀ K : Subgroup G, K.Normal → K ≤ M → K = ⊥ ∨ K = M := by
  let _ := Fintype.ofFinite G
  have hne : (Finset.univ.filter (fun K : Subgroup G => K.Normal ∧ K ≠ ⊥)).Nonempty := by
    refine ⟨⊤, Finset.mem_filter.mpr ⟨Finset.mem_univ _, inferInstance, ?_⟩⟩
    intro htop
    have : Nat.card G = 1 := by
      rw [← Subgroup.card_top, htop, Subgroup.card_bot]
    omega
  obtain ⟨M, hMmem, hMmin⟩ := Finset.exists_min_image _ (fun K : Subgroup G => Nat.card K) hne
  obtain ⟨hMn, hMne⟩ := (Finset.mem_filter.mp hMmem).2
  have hM_atom : ∀ K : Subgroup G, K.Normal → K ≤ M → K = ⊥ ∨ K = M := by
    intro K hKn hKM
    by_cases hKb : K = ⊥
    · exact Or.inl hKb
    · right
      have hKmem : K ∈ Finset.univ.filter (fun K : Subgroup G => K.Normal ∧ K ≠ ⊥) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hKn, hKb⟩
      have hle : Nat.card M ≤ Nat.card K := hMmin K hKmem
      exact Subgroup.eq_of_le_of_card_ge hKM hle
  have _ : M.Normal := hMn
  have hMcomm : ⁅M, M⁆ = ⊥ := by
    have hnorm : (⁅M, M⁆ : Subgroup G).Normal := Subgroup.commutator_normal M M
    have hle : ⁅M, M⁆ ≤ M := Subgroup.commutator_le_self M
    rcases hM_atom ⁅M, M⁆ hnorm hle with hbot | htop
    · exact hbot
    · exfalso
      have hsol : Group.IsSolvable M := inferInstance
      have hcomm_M : commutator M = ⊤ := by
        rw [← Subgroup.map_subtype_inj]
        have h1 : (⊤ : Subgroup M).map M.subtype = M := by ext x; simp
        have h2 : (commutator M).map M.subtype = ⁅M, M⁆ := by
          change Subgroup.map M.subtype ⁅(⊤ : Subgroup M), ⊤⁆ = ⁅M, M⁆
          rw [Subgroup.map_commutator, h1]
        rw [h1, h2, htop]
      have hds : ∀ n, derivedSeries M n = ⊤ := by
        intro n
        induction n with
        | zero => exact derivedSeries_zero M
        | succ n ih =>
          rw [derivedSeries_succ, ih]
          exact hcomm_M
      obtain ⟨n, hn⟩ := hsol.solvable
      rw [hds n] at hn
      have h1 : Nat.card M = 1 := by
        rw [← Subgroup.card_top, hn, Subgroup.card_bot]
      exact hMne ((Subgroup.card_eq_one).mp h1)
  have hMab : ∀ x ∈ M, ∀ y ∈ M, x * y = y * x := by
    intro x hx y hy
    have h1 : ⁅x, y⁆ ∈ ⁅M, M⁆ := Subgroup.commutator_mem_commutator hx hy
    rw [hMcomm, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at h1
    exact h1
  have hMcard_ne : Nat.card M ≠ 1 := fun h => hMne ((Subgroup.card_eq_one).mp h)
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hMcard_ne
  let K : Subgroup G :=
    { carrier := {x | x ∈ M ∧ x ^ p = 1}
      mul_mem' := by
        rintro a b ⟨haM, hap⟩ ⟨hbM, hbp⟩
        refine ⟨M.mul_mem haM hbM, ?_⟩
        rw [Commute.mul_pow (hMab a haM b hbM), hap, hbp, one_mul]
      one_mem' := ⟨M.one_mem, one_pow p⟩
      inv_mem' := by
        rintro a ⟨haM, hap⟩
        exact ⟨M.inv_mem haM, by rw [inv_pow, hap, inv_one]⟩ }
  have hKn : K.Normal := by
    constructor
    rintro a ⟨haM, hap⟩ g
    exact ⟨hMn.conj_mem a haM g, by rw [conj_pow, hap, mul_one, mul_inv_cancel]⟩
  have hKM : K ≤ M := fun _ hx => hx.1
  have hKne : K ≠ ⊥ := by
    obtain ⟨⟨x, hxM⟩, hxord⟩ := exists_elem_order_prime (G := M) hp hpdvd
    intro hKb
    have hxK : x ∈ K := by
      refine ⟨hxM, ?_⟩
      have h1 : (⟨x, hxM⟩ : M) ^ p = 1 := by
        rw [← hxord]; exact pow_orderOf_eq_one _
      exact congrArg Subtype.val h1
    rw [hKb, Subgroup.mem_bot] at hxK
    have hx1 : (⟨x, hxM⟩ : M) = 1 := Subtype.ext hxK
    rw [hx1, orderOf_one] at hxord
    exact hp.ne_one hxord.symm
  have hKeqM : K = M := (hM_atom K hKn hKM).resolve_left hKne
  refine ⟨p, M, hMn, ⟨hp, hMab, ?_, hMne⟩, hM_atom⟩
  intro x hx
  have : x ∈ K := hKeqM ▸ hx
  exact this.2

/-- Hall's theorem for finite solvable groups: for any predicate `π` on primes,
a finite solvable group has a Hall `π`-subgroup. -/
theorem exists_hall_pi (π : ℕ → Prop) :
    ∀ (n : ℕ) (G : Type) [Group G] [Finite G] [Group.IsSolvable G],
      Nat.card G = n → ∃ H : Subgroup G, IsHallPi π H := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ _ hcard
    by_cases h1 : Nat.card G ≤ 1
    · refine ⟨⊥, ?_, ?_⟩
      · intro p hp hpdvd
        rw [Subgroup.card_bot] at hpdvd
        exact absurd (Nat.le_of_dvd Nat.one_pos hpdvd) (not_le_of_gt hp.one_lt)
      · intro p hp hpdvd
        have hidx : (⊥ : Subgroup G).index = Nat.card G := Subgroup.index_bot
        rw [hidx] at hpdvd
        have := Nat.le_of_dvd (Nat.card_pos (α := G)) hpdvd
        have := hp.two_le; omega
    · have h1gt : 1 < Nat.card G := Nat.lt_of_not_ge h1
      obtain ⟨p, M, hMn, hMel, _⟩ := exists_min_normal_elemAbelian G h1gt
      have _ : M.Normal := hMn
      have hMgt : 1 < Nat.card M := by
        obtain ⟨d, hd, hMc⟩ := hMel.card_eq_pow
        rw [hMc]
        exact one_lt_pow₀ hMel.1.one_lt (by omega)
      have hQlt : Nat.card (G ⧸ M) < n := by
        rw [← hcard, ← M.card_mul_index, Subgroup.index_eq_card]
        exact lt_mul_of_one_lt_left (Nat.card_pos (α := G ⧸ M)) hMgt
      obtain ⟨Q, hQhall⟩ := ih (Nat.card (G ⧸ M)) hQlt (G ⧸ M) rfl
      let K : Subgroup G := Q.comap (QuotientGroup.mk' M)
      have hMK : M ≤ K := by
        intro m hm
        change QuotientGroup.mk' M m ∈ Q
        have hmk1 : QuotientGroup.mk' M m = 1 := (QuotientGroup.eq_one_iff m).mpr hm
        rw [hmk1]
        exact Q.one_mem
      have hKidx : K.index = Q.index :=
        Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective M)
      have hKcard : Nat.card K = Nat.card M * Nat.card Q := by
        have h1' : Nat.card K * K.index = Nat.card G := K.card_mul_index
        have h2' : Nat.card Q * Q.index = Nat.card (G ⧸ M) := Q.card_mul_index
        have h3' : Nat.card M * Nat.card (G ⧸ M) = Nat.card G := by
          rw [← Subgroup.index_eq_card]; exact M.card_mul_index
        rw [hKidx] at h1'
        have hidx_pos : 0 < Q.index := Nat.pos_of_ne_zero (by
          intro h0; rw [h0, mul_zero] at h2'; exact (Nat.card_pos (α := G ⧸ M)).ne' h2'.symm)
        nlinarith
      by_cases hpπ : π p
      · refine ⟨K, ?_, ?_⟩
        · intro q hq hqdvd
          rw [hKcard] at hqdvd
          rcases hq.dvd_mul.mp hqdvd with h1' | h2'
          · obtain ⟨d, _, hMc⟩ := hMel.card_eq_pow
            rw [hMc] at h1'
            have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hMel.1).mp (hq.dvd_of_dvd_pow h1')
            exact hqp ▸ hpπ
          · exact hQhall.1 q hq h2'
        · intro q hq hqdvd
          rw [hKidx] at hqdvd
          exact hQhall.2 q hq hqdvd
      · let M' : Subgroup K := M.subgroupOf K
        have _ : M'.Normal := Subgroup.normal_subgroupOf
        have hM'card : Nat.card M' = Nat.card M :=
          Nat.card_congr (Subgroup.subgroupOfEquivOfLe hMK).toEquiv
        have hM'idx : M'.index = Nat.card Q := by
          have h := M'.card_mul_index
          rw [hM'card, hKcard] at h
          exact Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := M)) h
        have hcop : Nat.Coprime (Nat.card M') M'.index := by
          rw [hM'card, hM'idx]
          refine Nat.coprime_of_dvd' (fun q hq hqM hqQ => ?_)
          obtain ⟨d, _, hMc⟩ := hMel.card_eq_pow
          rw [hMc] at hqM
          have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hMel.1).mp (hq.dvd_of_dvd_pow hqM)
          exact False.elim (hpπ (hqp ▸ hQhall.1 q hq hqQ))
        obtain ⟨H', hcomp⟩ := Subgroup.exists_right_complement'_of_coprime hcop
        let H : Subgroup G := H'.map K.subtype
        have hHcard : Nat.card H = Nat.card Q := by
          have h1' : Nat.card H = Nat.card H' :=
            Nat.card_congr (H'.equivMapOfInjective K.subtype Subtype.val_injective).symm.toEquiv
          have h2' := hcomp.card_mul_card
          rw [hM'card, hKcard] at h2'
          rw [h1']
          exact Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := M)) h2'
        have hHidx : H.index = Nat.card M * Q.index := by
          have h1' := H.card_mul_index
          have h2' := Q.card_mul_index
          have h3' : Nat.card M * Nat.card (G ⧸ M) = Nat.card G := by
            rw [← Subgroup.index_eq_card]; exact M.card_mul_index
          rw [hHcard] at h1'
          have hQpos : 0 < Nat.card Q := Nat.card_pos
          nlinarith
        refine ⟨H, ?_, ?_⟩
        · intro q hq hqdvd
          rw [hHcard] at hqdvd
          exact hQhall.1 q hq hqdvd
        · intro q hq hqdvd
          rw [hHidx] at hqdvd
          rcases hq.dvd_mul.mp hqdvd with h1' | h2'
          · obtain ⟨d, _, hMc⟩ := hMel.card_eq_pow
            rw [hMc] at h1'
            have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hMel.1).mp (hq.dvd_of_dvd_pow h1')
            exact hqp ▸ hpπ
          · exact hQhall.2 q hq h2'

/- Section 2: Sigma-reduced groups (SRData) and derived-series layer structure -/

/-- A witness that a finite group `G` is `σ`-reduced with ordered Sylow tower `primes`. -/
structure SRData (G : Type) [Group G] [Finite G] where
  primes : List ℕ
  nodup : primes.Nodup
  sylow : ℕ → Subgroup G
  elem : ∀ p ∈ primes, IsElemAbelian p (sylow p)
  normalizes : ∀ {i j : ℕ} (hi : i < primes.length) (hj : j < primes.length),
    i < j → sylow primes[i] ≤ normSub (sylow primes[j])
  card_eq : Nat.card G = (primes.map (fun p => Nat.card (sylow p))).prod
  irred : ∀ (i : ℕ) (hi : i < primes.length),
    ∀ K : Subgroup G, K ≤ sylow primes[i] →
      (∀ (j : ℕ) (hj : j < primes.length), j < i → sylow primes[j] ≤ normSub K) →
      K = ⊥ ∨ K = sylow primes[i]

namespace SRData

variable {G : Type} [Group G] [Finite G]

/-- Ordered join of the Sylow subgroups for a sublist `l` of `d.primes`. -/
def subProd (d : SRData G) (l : List ℕ) : Subgroup G :=
  l.foldr (fun p acc => d.sylow p ⊔ acc) ⊥

lemma sylow_le_subProd (d : SRData G) {l : List ℕ} {p : ℕ} (hp : p ∈ l) :
    d.sylow p ≤ d.subProd l := by
  induction l with
  | nil => cases hp
  | cons a t ih =>
    simp only [subProd, List.foldr_cons]
    rcases List.mem_cons.mp hp with rfl | ht
    · exact le_sup_left
    · exact (ih ht).trans le_sup_right

lemma subProd_le_of_forall (d : SRData G) {l : List ℕ} {K : Subgroup G}
    (h : ∀ p ∈ l, d.sylow p ≤ K) : d.subProd l ≤ K := by
  induction l with
  | nil => exact bot_le
  | cons a t ih =>
    simp only [subProd, List.foldr_cons]
    exact sup_le (h a List.mem_cons_self) (ih (fun p hp => h p (List.mem_cons_of_mem a hp)))

/-- Order of `subProd d l` for any sublist `l` of `d.primes` equals the product of the Sylow orders. -/
lemma card_subProd_of_sublist (d : SRData G) :
    ∀ {l : List ℕ}, List.Sublist l d.primes →
      Nat.card (d.subProd l) = (l.map (fun p => Nat.card (d.sylow p))).prod := by
  -- Prove a stronger form for sublists of a suffix `d.primes.drop k` so we know index ordering!
  have aux : ∀ (k : ℕ) (l : List ℕ), List.Sublist l (d.primes.drop k) →
      Nat.card (d.subProd l) = (l.map (fun p => Nat.card (d.sylow p))).prod ∧
      ∀ {i : ℕ} (hi : i < d.primes.length), i < k →
        d.sylow d.primes[i] ≤ normSub (d.subProd l) := by
    intro k l
    induction l generalizing k with
    | nil =>
      intro _
      refine ⟨by simp [subProd], fun hi _ g _ => ?_⟩
      simp [subProd, Subgroup.mem_normalizer_iff]
    | cons a t ih =>
      intro hsub
      have ha_mem_drop : a ∈ d.primes.drop k := hsub.subset List.mem_cons_self
      obtain ⟨m, hm, hma⟩ := List.getElem_of_mem ha_mem_drop
      have hm_lt : k + m < d.primes.length := by
        simp only [List.length_drop] at hm; omega
      have hpa : d.primes[k + m] = a := by
        simpa [List.getElem_drop] using hma
      -- Extract that List.Sublist t (d.primes.drop (k + m + 1))
      have ht_sub : List.Sublist t (d.primes.drop (k + m + 1) ):= by
        have hdrop_eq : d.primes.drop k = (d.primes.drop k).take m ++ a :: d.primes.drop (k + m + 1) := by
          have h1 := (List.take_append_drop m (d.primes.drop k)).symm
          rw [List.drop_drop] at h1
          have h2 : d.primes.drop (k + m) = a :: d.primes.drop (k + m + 1) := by
            rw [← hpa]
            exact List.drop_eq_getElem_cons hm_lt
          rw [h2] at h1
          exact h1
        -- Since d.primes.Nodup, a does not occur in (d.primes.drop k).take m
        have hnodup_drop : (d.primes.drop k).Nodup := d.nodup.sublist (List.drop_sublist k d.primes)
        have ha_not_take : a ∉ (d.primes.drop k).take m := by
          rw [hdrop_eq] at hnodup_drop
          have hdisj := List.nodup_append.mp hnodup_drop
          exact fun hmem => hdisj.2.2 a hmem a List.mem_cons_self rfl
        rw [hdrop_eq] at hsub
        -- Walk across the prefix where `a` does not appear
        generalize (d.primes.drop k).take m = pre at ha_not_take hsub
        induction pre with
        | nil =>
          simp only [List.nil_append] at hsub
          exact List.cons_sublist_cons.mp hsub
        | cons b bs ihp =>
          simp only [List.cons_append] at hsub
          have hba : b ≠ a := fun h => ha_not_take (h ▸ List.mem_cons_self)
          cases hsub with
          | cons _ hrest =>
            exact ihp (fun h => ha_not_take (List.mem_cons_of_mem b h)) hrest
          | cons_cons _ _ => exact absurd rfl hba
      obtain ⟨ht_card, ht_norm⟩ := ih (k + m + 1) ht_sub
      have ha_norm_t : d.sylow a ≤ normSub (d.subProd t) := by
        rw [← hpa]
        exact ht_norm hm_lt (by omega)
      have ha_cop_t : Nat.Coprime (Nat.card (d.sylow a)) (Nat.card (d.subProd t)) := by
        rw [ht_card]
        refine Nat.coprime_list_prod_right_iff.mpr ?_
        intro x hx
        rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
        have ha_mem : a ∈ d.primes := hpa ▸ List.getElem_mem hm_lt
        have hq_mem : q ∈ d.primes := (ht_sub.trans (List.drop_sublist _ _)).subset hq
        have haq : a ≠ q := by
          intro heq; subst heq
          have hnod : (a :: d.primes.drop (k + m + 1)).Nodup := by
            have := d.nodup.sublist (List.drop_sublist (k + m) d.primes)
            rwa [List.drop_eq_getElem_cons hm_lt, hpa] at this
          exact (List.nodup_cons.mp hnod).1 (ht_sub.subset hq)
        exact (d.elem a ha_mem).coprime_of_ne (d.elem q hq_mem) haq
      refine ⟨?_, ?_⟩
      · simp only [List.map_cons, List.prod_cons]
        change Nat.card ↥(d.sylow a ⊔ d.subProd t) = _
        rw [card_sup_of_normalizes_coprime ha_norm_t ha_cop_t, ht_card]
      · intro i hi hik
        have hi_a : d.sylow d.primes[i] ≤ normSub (d.sylow a) := by
          rw [← hpa]
          exact d.normalizes hi hm_lt (by omega)
        have hi_t : d.sylow d.primes[i] ≤ normSub (d.subProd t) :=
          ht_norm hi (by omega)
        simp only [subProd, List.foldr_cons]
        intro g hg
        rw [Subgroup.mem_normalizer_iff]
        have hga := Subgroup.mem_normalizer_iff.mp (hi_a hg)
        have hgt := Subgroup.mem_normalizer_iff.mp (hi_t hg)
        intro x
        constructor
        · intro hx
          have hle : d.sylow a ⊔ d.subProd t ≤
              (d.sylow a ⊔ d.subProd t).comap (MulAut.conj g).toMonoidHom := by
            refine sup_le ?_ ?_
            · intro u hu
              exact Subgroup.mem_sup_left ((hga u).mp hu)
            · intro u hu
              exact Subgroup.mem_sup_right ((hgt u).mp hu)
          exact hle hx
        · intro hx
          have hle : d.sylow a ⊔ d.subProd t ≤
              (d.sylow a ⊔ d.subProd t).comap (MulAut.conj g⁻¹).toMonoidHom := by
            refine sup_le ?_ ?_
            · intro u hu
              have hu' : g⁻¹ * u * g ∈ d.sylow a := by
                have := (hga (g⁻¹ * u * g)).mpr (by simpa [mul_assoc] using hu)
                exact this
              exact Subgroup.mem_sup_left (by simpa [MulAut.conj_apply, inv_inv] using hu')
            · intro u hu
              have hu' : g⁻¹ * u * g ∈ d.subProd t :=
                (hgt (g⁻¹ * u * g)).mpr (by simpa [mul_assoc] using hu)
              exact Subgroup.mem_sup_right (by simpa [MulAut.conj_apply, inv_inv] using hu')
          have := hle hx
          simpa [subProd, MulAut.conj_apply, mul_assoc] using this
  intro l hsub
  exact (aux 0 l (by simpa using hsub)).1

lemma subProd_primes_eq_top (d : SRData G) : d.subProd d.primes = ⊤ := by
  apply Subgroup.eq_top_of_le_card
  rw [d.card_subProd_of_sublist (List.Sublist.refl _), d.card_eq]

lemma primeFactors_eq (d : SRData G) : (Nat.card G).primeFactors = d.primes.toFinset := by
  rw [d.card_eq]
  have aux : ∀ l : List ℕ, (∀ p ∈ l, IsElemAbelian p (d.sylow p)) →
      (l.map (fun p => Nat.card (d.sylow p))).prod.primeFactors = l.toFinset := by
    intro l hl
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.prod_cons, List.toFinset_cons]
      have ha := hl a List.mem_cons_self
      have ht := ih (fun p hp => hl p (List.mem_cons_of_mem a hp))
      have ha_ne : Nat.card (d.sylow a) ≠ 0 := Nat.card_pos.ne'
      have ht_ne : (t.map (fun p => Nat.card (d.sylow p))).prod ≠ 0 := by
        refine List.prod_ne_zero (fun h0 => ?_)
        rcases List.mem_map.mp h0 with ⟨q, _, hq0⟩; exact Nat.card_pos.ne' hq0
      rw [Nat.primeFactors_mul ha_ne ht_ne, ha.primeFactors_eq, ht, Finset.singleton_union]
  exact aux d.primes d.elem

/-- Fact (b): if `i < j`, then `sylow primes[i]` acts either faithfully or trivially
on `sylow primes[j]`. -/
lemma faithful_or_trivial (d : SRData G) {i j : ℕ}
    (hi : i < d.primes.length) (hj : j < d.primes.length) (hij : i < j) :
    d.sylow d.primes[i] ⊓ Subgroup.centralizer (d.sylow d.primes[j] : Set G) = ⊥ ∨
    d.sylow d.primes[i] ≤ Subgroup.centralizer (d.sylow d.primes[j] : Set G) := by
  let P := d.sylow d.primes[i]
  let Q := d.sylow d.primes[j]
  let C := P ⊓ Subgroup.centralizer (Q : Set G)
  have hCnorm : ∀ (k : ℕ) (hk : k < d.primes.length), k < i → d.sylow d.primes[k] ≤ normSub C := by
    intro k hk hki g hg
    rw [Subgroup.mem_normalizer_iff]
    have hP := Subgroup.mem_normalizer_iff.mp (d.normalizes hk hi hki hg)
    have hQ := Subgroup.mem_normalizer_iff.mp (d.normalizes hk hj (hki.trans hij) hg)
    intro x
    constructor
    · rintro ⟨hxP, hxC⟩
      refine ⟨(hP x).mp hxP, ?_⟩
      intro y hy
      have hy' : g⁻¹ * y * g ∈ Q := (hQ (g⁻¹ * y * g)).mpr (by simpa [mul_assoc] using hy)
      have hcomm := hxC (g⁻¹ * y * g) hy'
      calc y * (g * x * g⁻¹) = g * ((g⁻¹ * y * g) * x) * g⁻¹ := by group
        _ = g * (x * (g⁻¹ * y * g)) * g⁻¹ := by rw [hcomm]
        _ = (g * x * g⁻¹) * y := by group
    · rintro ⟨hgxP, hgxC⟩
      refine ⟨(hP x).mpr hgxP, ?_⟩
      intro y hy
      have hgy : g * y * g⁻¹ ∈ Q := (hQ y).mp hy
      have hcomm := hgxC (g * y * g⁻¹) hgy
      have h1 : g * (y * x) * g⁻¹ = g * (x * y) * g⁻¹ := by
        calc g * (y * x) * g⁻¹ = (g * y * g⁻¹) * (g * x * g⁻¹) := by group
          _ = (g * x * g⁻¹) * (g * y * g⁻¹) := hcomm
          _ = g * (x * y) * g⁻¹ := by group
      exact mul_left_cancel (mul_right_cancel h1)
  rcases d.irred i hi C inf_le_left hCnorm with hbot | heq
  · exact Or.inl hbot
  · right
    intro x hx
    have : x ∈ C := heq.symm ▸ hx
    exact this.2

/-- Every normal subgroup `N ⊴ G` either contains `sylow p` or intersects it trivially! -/
lemma sylow_inf_normal_eq_bot_or_le (d : SRData G) (N : Subgroup G) [N.Normal]
    {p : ℕ} (hp : p ∈ d.primes) :
    d.sylow p ⊓ N = ⊥ ∨ d.sylow p ≤ N := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  have hnorm : ∀ (j : ℕ) (hj : j < d.primes.length), j < i →
      d.sylow d.primes[j] ≤ normSub (d.sylow d.primes[i] ⊓ N) := by
    intro j hj hji g hg
    rw [Subgroup.mem_normalizer_iff]
    have hP := Subgroup.mem_normalizer_iff.mp (d.normalizes hj hi hji hg)
    intro x
    constructor
    · rintro ⟨hxP, hxN⟩
      exact ⟨(hP x).mp hxP, Subgroup.Normal.conj_mem inferInstance x hxN g⟩
    · rintro ⟨hgxP, hgxN⟩
      refine ⟨(hP x).mpr hgxP, ?_⟩
      have := Subgroup.Normal.conj_mem inferInstance (g * x * g⁻¹) hgxN g⁻¹
      simpa [mul_assoc] using this
  rcases d.irred i hi (d.sylow d.primes[i] ⊓ N) inf_le_left hnorm with hbot | heq
  · exact Or.inl hbot
  · right
    intro x hx
    have : x ∈ d.sylow d.primes[i] ⊓ N := heq.symm ▸ hx
    exact this.2

/-- Every `d.sylow p` is a Sylow `p`-subgroup of `G` (its order is the full `p`-part of `|G|`),
so if `p ∣ |N|` for `N ⊴ G`, then `d.sylow p ≤ N`! -/
lemma sylow_le_normal_of_dvd (d : SRData G) (N : Subgroup G) [N.Normal]
    {p : ℕ} (hp : p ∈ d.primes) (hpdvd : p ∣ Nat.card N) : d.sylow p ≤ N := by
  rcases d.sylow_inf_normal_eq_bot_or_le N hp with hbot | hle
  · exfalso
    have hel := d.elem p hp
    have _ : Fact p.Prime := ⟨hel.1⟩
    obtain ⟨x, hxN, hxord⟩ : ∃ x ∈ N, orderOf x = p := by
      obtain ⟨⟨x, hxN⟩, hord⟩ := exists_elem_order_prime (G := N) hel.1 hpdvd
      exact ⟨x, hxN, (Subgroup.orderOf_coe (⟨x, hxN⟩ : N)).trans hord⟩
    -- Build a Sylow p-subgroup containing d.sylow p and a Sylow p-subgroup containing ⟨x⟩
    have hPcard : Nat.card (d.sylow p) = p ^ (Nat.card G).factorization p := by
      -- Since all other factors in d.card_eq are coprime to p
      have hcop_rest : Nat.Coprime (Nat.card (d.sylow p))
          ((d.primes.erase p).map (fun q => Nat.card (d.sylow q))).prod := by
        refine Nat.coprime_list_prod_right_iff.mpr ?_
        intro y hy
        rcases List.mem_map.mp hy with ⟨q, hq, rfl⟩
        have hq_mem : q ∈ d.primes := List.mem_of_mem_erase hq
        have hpq : p ≠ q := fun heq => by
          subst heq
          exact (List.Nodup.not_mem_erase d.nodup) hq
        exact hel.coprime_of_ne (d.elem q hq_mem) hpq
      have hprod_eq : Nat.card G = Nat.card (d.sylow p) *
          ((d.primes.erase p).map (fun q => Nat.card (d.sylow q))).prod := by
        rw [d.card_eq]
        have hperm : d.primes.Perm (p :: d.primes.erase p) := List.perm_cons_erase hp
        simpa using (hperm.map (fun q => Nat.card (d.sylow q))).prod_eq
      obtain ⟨a, _, ha⟩ := hel.card_eq_pow
      rw [hprod_eq, ha]
      have hnotdvd : ¬ p ∣ ((d.primes.erase p).map (fun q => Nat.card (d.sylow q))).prod := by
        intro hdvd
        have hp1 : p ∣ p ^ a := dvd_pow_self p (by omega : a ≠ 0)
        rw [ha] at hcop_rest
        exact hel.1.not_dvd_one (hcop_rest.gcd_eq_one ▸ Nat.dvd_gcd hp1 hdvd)
      have hne0 : ((d.primes.erase p).map (fun q => Nat.card (d.sylow q))).prod ≠ 0 := by
        refine List.prod_ne_zero (fun h0 => ?_)
        rcases List.mem_map.mp h0 with ⟨q, _, hq0⟩; exact Nat.card_pos.ne' hq0
      rw [Nat.factorization_mul (pow_ne_zero a hel.1.ne_zero) hne0, Finsupp.add_apply,
        hel.1.factorization_pow, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd hnotdvd, add_zero]
    -- Every Sylow p-subgroup of G has the same order as d.sylow p, so d.sylow p IS a Sylow p-subgroup!
    obtain ⟨S, hPS⟩ := hel.isPGroup.exists_le_sylow
    have hSeq : (S : Subgroup G) = d.sylow p := by
      exact (Subgroup.eq_of_le_of_card_ge hPS (by rw [hPcard, Sylow.card_eq_multiplicity, Nat.factorization_def _ hel.1])).symm
    -- Put zpowers x into some Sylow p-subgroup S', then conjugate S' to S
    have hx_pgroup : IsPGroup p (Subgroup.zpowers x) := by
      intro y
      refine ⟨1, ?_⟩
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp y.2
      ext
      simp only [Subgroup.coe_pow, OneMemClass.coe_one, pow_one, ← hk]
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← hxord,
        pow_orderOf_eq_one, one_zpow]
    obtain ⟨S', hS'x⟩ := hx_pgroup.exists_le_sylow
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G S S'
    have hxS' : x ∈ ((g • S : Sylow p G) : Set G) := by
      rw [hg]; exact hS'x (Subgroup.mem_zpowers x)
    rw [Sylow.coe_smul] at hxS'
    rcases hxS' with ⟨s, hsS, hgs⟩
    have hs_eq : s = g⁻¹ * x * g := by
      have h1 : g * s * g⁻¹ = x := by simpa [MulAut.conj_apply] using hgs
      calc s = g⁻¹ * (g * s * g⁻¹) * g := by group
        _ = g⁻¹ * x * g := by rw [h1]
    have hsP : s ∈ d.sylow p := hSeq ▸ hsS
    have hsN : s ∈ N := by
      rw [hs_eq]
      simpa [inv_inv] using Subgroup.Normal.conj_mem ‹N.Normal› x hxN g⁻¹
    have hs1 : s = 1 := by
      have : s ∈ d.sylow p ⊓ N := ⟨hsP, hsN⟩
      rwa [hbot, Subgroup.mem_bot] at this
    have hx1 : x = 1 := by
      have h1 : g * s * g⁻¹ = x := by simpa [MulAut.conj_apply] using hgs
      rw [hs1, mul_one, mul_inv_cancel] at h1
      exact h1.symm
    rw [hx1, orderOf_one] at hxord
    exact hel.1.ne_one hxord.symm
  · exact hle

/-- Every normal subgroup `N ⊴ G` of a `σ`-reduced group is the product of the Sylow subgroups
contained in it, hence a normal Hall subgroup. -/
lemma normal_eq_subProd (d : SRData G) (N : Subgroup G) [N.Normal] :
    N = d.subProd (d.primes.filter (fun p => decide (d.sylow p ≤ N))) := by
  let l := d.primes.filter (fun p => decide (d.sylow p ≤ N))
  have hsub : List.Sublist l (d.primes ):= List.filter_sublist
  have hle : d.subProd l ≤ N := by
    apply d.subProd_le_of_forall
    intro p hp
    exact of_decide_eq_true (List.mem_filter.mp hp).2
  suffices hcard_le : Nat.card N ≤ Nat.card (d.subProd l) from (Subgroup.eq_of_le_of_card_ge hle hcard_le).symm
  -- Show Nat.card N ∣ Nat.card (d.subProd l) by checking prime power divisibility!
  have hcard_l : Nat.card (d.subProd l) = (l.map (fun p => Nat.card (d.sylow p))).prod :=
    d.card_subProd_of_sublist hsub
  have hdvd : Nat.card N ∣ Nat.card (d.subProd l) := by
    have hNpos : Nat.card N ≠ 0 := Nat.card_pos.ne'
    have hLpos : Nat.card (d.subProd l) ≠ 0 := Nat.card_pos.ne'
    rw [← Nat.factorization_le_iff_dvd hNpos hLpos]
    intro p
    by_cases hpdvd : p ∣ Nat.card N
    · by_cases hp : p.Prime
      · have hpG : p ∣ Nat.card G := hpdvd.trans (Subgroup.card_subgroup_dvd_card N)
        have hp_mem : p ∈ d.primes := by
          have : p ∈ (Nat.card G).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpG, Nat.card_pos.ne'⟩
          rw [d.primeFactors_eq] at this
          exact List.mem_toFinset.mp this
        have hPleN : d.sylow p ≤ N := d.sylow_le_normal_of_dvd N hp_mem hpdvd
        have hp_l : p ∈ l := List.mem_filter.mpr ⟨hp_mem, decide_eq_true hPleN⟩
        have hP_le_l : d.sylow p ≤ d.subProd l := d.sylow_le_subProd hp_l
        have h1 : (Nat.card N).factorization p ≤ (Nat.card G).factorization p :=
          (Nat.factorization_le_iff_dvd hNpos Nat.card_pos.ne').mpr
            (Subgroup.card_subgroup_dvd_card N) p
        -- And (Nat.card G).factorization p = (Nat.card (d.sylow p)).factorization p ≤ (Nat.card (d.subProd l)).factorization p!
        have hcop_rest : Nat.Coprime (Nat.card (d.sylow p))
            ((d.primes.erase p).map (fun q => Nat.card (d.sylow q))).prod := by
          refine Nat.coprime_list_prod_right_iff.mpr ?_
          intro y hy
          rcases List.mem_map.mp hy with ⟨q, hq, rfl⟩
          have hq_mem : q ∈ d.primes := List.mem_of_mem_erase hq
          have hpq : p ≠ q := fun heq => (List.Nodup.not_mem_erase d.nodup) (heq ▸ hq)
          exact (d.elem p hp_mem).coprime_of_ne (d.elem q hq_mem) hpq
        have hprod_eq : Nat.card G = Nat.card (d.sylow p) *
            ((d.primes.erase p).map (fun q => Nat.card (d.sylow q))).prod := by
          rw [d.card_eq]
          have hperm : d.primes.Perm (p :: d.primes.erase p) := List.perm_cons_erase hp_mem
          simpa using (hperm.map (fun q => Nat.card (d.sylow q))).prod_eq
        have hne0 : ((d.primes.erase p).map (fun q => Nat.card (d.sylow q))).prod ≠ 0 := by
          refine List.prod_ne_zero (fun h0 => ?_)
          rcases List.mem_map.mp h0 with ⟨q, _, hq0⟩; exact Nat.card_pos.ne' hq0
        have hnotdvd : ¬ p ∣ ((d.primes.erase p).map (fun q => Nat.card (d.sylow q))).prod := by
          intro h2
          obtain ⟨a, ha1, ha⟩ := (d.elem p hp_mem).card_eq_pow
          have hp1 : p ∣ Nat.card (d.sylow p) := by rw [ha]; exact dvd_pow_self p (by omega)
          exact hp.not_dvd_one (hcop_rest.gcd_eq_one ▸ Nat.dvd_gcd hp1 h2)
        have h2 : (Nat.card G).factorization p = (Nat.card (d.sylow p)).factorization p := by
          rw [hprod_eq, Nat.factorization_mul Nat.card_pos.ne' hne0, Finsupp.add_apply,
            Nat.factorization_eq_zero_of_not_dvd hnotdvd, add_zero]
        have h3 : (Nat.card (d.sylow p)).factorization p ≤ (Nat.card (d.subProd l)).factorization p :=
          (Nat.factorization_le_iff_dvd Nat.card_pos.ne' hLpos).mpr
            (Subgroup.card_dvd_of_le hP_le_l) p
        omega
      · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_dvd hpdvd]; exact Nat.zero_le _
  exact Nat.le_of_dvd Nat.card_pos hdvd

lemma normal_primeFactors_eq (d : SRData G) (N : Subgroup G) [N.Normal] :
    (Nat.card N).primeFactors =
      (d.primes.filter (fun p => decide (d.sylow p ≤ N))).toFinset := by
  let l := d.primes.filter (fun p => decide (d.sylow p ≤ N))
  have hN : N = d.subProd l := d.normal_eq_subProd N
  have hcard : Nat.card N = (l.map (fun p => Nat.card (d.sylow p))).prod := by
    rw [hN]; exact d.card_subProd_of_sublist List.filter_sublist
  rw [hcard]
  have aux : ∀ m : List ℕ, (∀ p ∈ m, IsElemAbelian p (d.sylow p)) →
      (m.map (fun p => Nat.card (d.sylow p))).prod.primeFactors = m.toFinset := by
    intro m hm
    induction m with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.prod_cons, List.toFinset_cons]
      have ha := hm a List.mem_cons_self
      have ht := ih (fun p hp => hm p (List.mem_cons_of_mem a hp))
      have ht_ne : (t.map (fun p => Nat.card (d.sylow p))).prod ≠ 0 := by
        refine List.prod_ne_zero (fun h0 => ?_)
        rcases List.mem_map.mp h0 with ⟨q, _, hq0⟩; exact Nat.card_pos.ne' hq0
      rw [Nat.primeFactors_mul Nat.card_pos.ne' ht_ne, ha.primeFactors_eq, ht, Finset.singleton_union]
  exact aux l (fun p hp => d.elem p (List.mem_filter.mp hp).1)

/-- Primes in the `k`-th derived layer of `d : SRData G`. -/
noncomputable def layerPrimes (d : SRData G) (k : ℕ) : List ℕ :=
  d.primes.filter (fun p =>
    decide (d.sylow p ≤ derivedSeries G k ∧ ¬ d.sylow p ≤ derivedSeries G (k + 1)))

lemma mem_layerPrimes_iff (d : SRData G) (k p : ℕ) :
    p ∈ d.layerPrimes k ↔
      p ∈ d.primes ∧ d.sylow p ≤ derivedSeries G k ∧ ¬ d.sylow p ≤ derivedSeries G (k + 1) := by
  simp only [layerPrimes, List.mem_filter, decide_eq_true_eq]

/-- Any two Sylow subgroups in the same derived layer commute elementwise. -/
lemma layerPrimes_commute (d : SRData G) {k p q : ℕ}
    (hp : p ∈ d.layerPrimes k) (hq : q ∈ d.layerPrimes k) :
    ∀ x ∈ d.sylow p, ∀ y ∈ d.sylow q, x * y = y * x := by
  obtain ⟨hp_mem, hp_le, hp_nle⟩ := (d.mem_layerPrimes_iff k p).mp hp
  obtain ⟨hq_mem, hq_le, hq_nle⟩ := (d.mem_layerPrimes_iff k q).mp hq
  by_cases hpq : p = q
  · subst hpq; exact (d.elem p hp_mem).2.1
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp_mem
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq_mem
    have hij_ne : i ≠ j := fun h => hpq (by subst h; rfl)
    rcases lt_or_gt_of_ne hij_ne with hij | hji
    · intro x hx y hy
      have hcomm1 : ⁅x, y⁆ ∈ derivedSeries G (k + 1) := by
        rw [derivedSeries_succ]
        exact Subgroup.commutator_mem_commutator (hp_le hx) (hq_le hy)
      have hcomm2 : ⁅x, y⁆ ∈ d.sylow d.primes[j] := by
        have hxy : x * y * x⁻¹ ∈ d.sylow d.primes[j] :=
          (Subgroup.mem_normalizer_iff.mp (d.normalizes hi hj hij hx) y).mp hy
        have : ⁅x, y⁆ = (x * y * x⁻¹) * y⁻¹ := by simp [commutatorElement_def, mul_assoc]
        rw [this]
        exact (d.sylow d.primes[j]).mul_mem hxy ((d.sylow d.primes[j]).inv_mem hy)
      have hbot : d.sylow d.primes[j] ⊓ derivedSeries G (k + 1) = ⊥ :=
        (d.sylow_inf_normal_eq_bot_or_le (derivedSeries G (k + 1)) hq_mem).resolve_right hq_nle
      have h1 : ⁅x, y⁆ = 1 := by
        have : ⁅x, y⁆ ∈ d.sylow d.primes[j] ⊓ derivedSeries G (k + 1) := ⟨hcomm2, hcomm1⟩
        rwa [hbot, Subgroup.mem_bot] at this
      exact commutatorElement_eq_one_iff_mul_comm.mp h1
    · intro x hx y hy
      have hcomm1 : ⁅y, x⁆ ∈ derivedSeries G (k + 1) := by
        rw [derivedSeries_succ]
        exact Subgroup.commutator_mem_commutator (hq_le hy) (hp_le hx)
      have hcomm2 : ⁅y, x⁆ ∈ d.sylow d.primes[i] := by
        have hyx : y * x * y⁻¹ ∈ d.sylow d.primes[i] :=
          (Subgroup.mem_normalizer_iff.mp (d.normalizes hj hi hji hy) x).mp hx
        have : ⁅y, x⁆ = (y * x * y⁻¹) * x⁻¹ := by simp [commutatorElement_def, mul_assoc]
        rw [this]
        exact (d.sylow d.primes[i]).mul_mem hyx ((d.sylow d.primes[i]).inv_mem hx)
      have hbot : d.sylow d.primes[i] ⊓ derivedSeries G (k + 1) = ⊥ :=
        (d.sylow_inf_normal_eq_bot_or_le (derivedSeries G (k + 1)) hp_mem).resolve_right hp_nle
      have h1 : ⁅y, x⁆ = 1 := by
        have : ⁅y, x⁆ ∈ d.sylow d.primes[i] ⊓ derivedSeries G (k + 1) := ⟨hcomm2, hcomm1⟩
        rwa [hbot, Subgroup.mem_bot] at this
      exact (commutatorElement_eq_one_iff_mul_comm.mp h1).symm

/-- Product of pairwise commuting elements of pairwise coprime prime orders has order equal to the product. -/
lemma exists_elem_prod_primes {G : Type*} [Group G] [Finite G] (l : List ℕ) (hl : l.Nodup)
    (P : ℕ → Subgroup G) (helem : ∀ p ∈ l, IsElemAbelian p (P p))
    (hcomm : ∀ p ∈ l, ∀ q ∈ l, ∀ x ∈ P p, ∀ y ∈ P q, x * y = y * x) :
    ∃ g : G, g ∈ l.foldr (fun p acc => P p ⊔ acc) ⊥ ∧ orderOf g = l.prod := by
  induction l with
  | nil =>
    exact ⟨1, Subgroup.one_mem _, by simp⟩
  | cons p t ih =>
    obtain ⟨hp_not_t, ht_nodup⟩ := List.nodup_cons.mp hl
    obtain ⟨g, hg_mem, hg_ord⟩ := ih ht_nodup
      (fun q hq => helem q (List.mem_cons_of_mem p hq))
      (fun q hq r hr => hcomm q (List.mem_cons_of_mem p hq) r (List.mem_cons_of_mem p hr))
    have hp_el := helem p List.mem_cons_self
    obtain ⟨d, hd, hPcard⟩ := hp_el.card_eq_pow
    have hpdvd : p ∣ Nat.card (P p) := by rw [hPcard]; exact dvd_pow_self p (by omega)
    obtain ⟨⟨x, hxP⟩, hxord⟩ := exists_elem_order_prime (G := P p) hp_el.1 hpdvd
    have hxord' : orderOf x = p := (Subgroup.orderOf_coe (⟨x, hxP⟩ : P p)).trans hxord
    have hxg_comm : Commute x g := by
      have hfold : ∀ (m : List ℕ), (∀ q ∈ m, P q ≤ Subgroup.centralizer {x}) →
          m.foldr (fun q acc => P q ⊔ acc) ⊥ ≤ Subgroup.centralizer {x} := by
        intro m hm
        induction m with
        | nil => exact bot_le
        | cons q r ihr =>
          simp only [List.foldr_cons]
          exact sup_le (hm q List.mem_cons_self) (ihr (fun a ha => hm a (List.mem_cons_of_mem q ha)))
      have hle : t.foldr (fun q acc => P q ⊔ acc) ⊥ ≤ Subgroup.centralizer {x} := by
        apply hfold
        intro q hq y hy z hz
        rw [Set.mem_singleton_iff] at hz; rw [hz]
        exact hcomm p List.mem_cons_self q (List.mem_cons_of_mem p hq) x hxP y hy
      exact hle hg_mem x (Set.mem_singleton x)
    have hcop : Nat.Coprime (orderOf x) (orderOf g) := by
      rw [hxord', hg_ord]
      refine Nat.coprime_list_prod_right_iff.mpr ?_
      intro q hq
      have hpq : p ≠ q := fun heq => hp_not_t (heq ▸ hq)
      exact (Nat.coprime_primes hp_el.1 (helem q (List.mem_cons_of_mem p hq)).1).mpr hpq
    refine ⟨x * g, ?_, ?_⟩
    · simp only [List.foldr_cons]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hxP) (Subgroup.mem_sup_right hg_mem)
    · rw [hxg_comm.orderOf_mul_eq_mul_orderOf_of_coprime hcop, hxord', hg_ord, List.prod_cons]

/-- Every derived layer has size at most `maxOrderPrimes G`. -/
lemma layerPrimes_length_le_maxOrderPrimes (d : SRData G) (k : ℕ) :
    (d.layerPrimes k).length ≤ maxOrderPrimes G := by
  have hnod : (d.layerPrimes k).Nodup := d.nodup.sublist List.filter_sublist
  obtain ⟨g, _, hgord⟩ := exists_elem_prod_primes (d.layerPrimes k) hnod d.sylow
    (fun p hp => d.elem p (List.mem_filter.mp hp).1)
    (fun p hp q hq => d.layerPrimes_commute hp hq)
  have hpf : (orderOf g).primeFactors = (d.layerPrimes k).toFinset := by
    rw [hgord]
    have aux : ∀ l : List ℕ, (∀ p ∈ l, p.Prime) → l.prod.primeFactors = l.toFinset := by
      intro l hl
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.prod_cons, List.toFinset_cons]
        have ha := hl a List.mem_cons_self
        have ht_ne : t.prod ≠ 0 := List.prod_ne_zero (fun h0 => (hl 0 (List.mem_cons_of_mem a h0)).ne_zero rfl)
        rw [Nat.primeFactors_mul ha.ne_zero ht_ne, ha.primeFactors,
          ih (fun p hp => hl p (List.mem_cons_of_mem a hp)), Finset.singleton_union]
    exact aux _ (fun p hp => (d.elem p (List.mem_filter.mp hp).1).1)
  have hlen : (d.layerPrimes k).length = (orderOf g).primeFactors.card := by
    rw [hpf, List.toFinset_card_of_nodup hnod]
  rw [hlen]
  exact orderOf_primeFactors_card_le_max G g

/-- Fact (c) faithfulness: if `q` lies in layer `k + 1`, then some `p` in layer `k`
precedes `q` in `d.primes` and acts faithfully on `d.sylow q`. -/
lemma exists_faithful_prev_layer (d : SRData G) {k q : ℕ} (hq : q ∈ d.layerPrimes (k + 1)) :
    ∃ (i j : ℕ) (hi : i < d.primes.length) (hj : j < d.primes.length),
      i < j ∧ d.primes[j] = q ∧ d.primes[i] ∈ d.layerPrimes k ∧
      d.sylow d.primes[i] ⊓ Subgroup.centralizer (d.sylow q : Set G) = ⊥ := by
  obtain ⟨hq_mem, hq_le, hq_nle⟩ := (d.mem_layerPrimes_iff (k + 1) q).mp hq
  obtain ⟨j, hj, hjq⟩ := List.getElem_of_mem hq_mem
  by_contra hall
  -- Every p ∈ layerPrimes k must centralize d.sylow q!
  have hcentral : ∀ p ∈ d.layerPrimes k, d.sylow p ≤ Subgroup.centralizer (d.sylow q : Set G) := by
    intro p hp
    obtain ⟨hp_mem, hp_le, hp_nle⟩ := (d.mem_layerPrimes_iff k p).mp hp
    obtain ⟨i, hi, hip⟩ := List.getElem_of_mem hp_mem
    have hij_ne : i ≠ j := by
      intro heq
      have hpq : p = q := by subst heq; exact hip.symm.trans hjq
      exact hp_nle (hpq ▸ hq_le)
    rcases lt_or_gt_of_ne hij_ne with hij | hji
    · rcases d.faithful_or_trivial hi hj hij with hfaith | htriv
      · exfalso
        apply hall
        exact ⟨i, j, hi, hj, hij, hjq, hip ▸ hp, by rwa [hjq] at hfaith⟩
      · rwa [hip, hjq] at htriv
    · -- j < i: Q normalizes P, so [Q, P] ≤ P ⊓ derivedSeries G (k+1) = ⊥!
      have hbot : d.sylow p ⊓ derivedSeries G (k + 1) = ⊥ :=
        (d.sylow_inf_normal_eq_bot_or_le (derivedSeries G (k + 1)) hp_mem).resolve_right hp_nle
      intro x hx y hy
      have h1 : ⁅y, x⁆ ∈ derivedSeries G (k + 1) := by
        have hy_k1 : y ∈ derivedSeries G (k + 1) := hq_le hy
        have hxyx : x * y⁻¹ * x⁻¹ ∈ derivedSeries G (k + 1) :=
          Subgroup.Normal.conj_mem (derivedSeries_normal G (k + 1)) y⁻¹
            ((derivedSeries G (k + 1)).inv_mem hy_k1) x
        have : ⁅y, x⁆ = y * (x * y⁻¹ * x⁻¹) := by simp [commutatorElement_def, mul_assoc]
        rw [this]
        exact (derivedSeries G (k + 1)).mul_mem hy_k1 hxyx
      have h2 : ⁅y, x⁆ ∈ d.sylow p := by
        have hyx : y * x * y⁻¹ ∈ d.sylow p := by
          have hn := d.normalizes hj hi hji
          rw [hjq, hip] at hn
          exact (Subgroup.mem_normalizer_iff.mp (hn hy) x).mp hx
        have : ⁅y, x⁆ = (y * x * y⁻¹) * x⁻¹ := by simp [commutatorElement_def, mul_assoc]
        rw [this]
        exact (d.sylow p).mul_mem hyx ((d.sylow p).inv_mem hx)
      have hcomm1 : ⁅y, x⁆ = 1 := by
        have : ⁅y, x⁆ ∈ d.sylow p ⊓ derivedSeries G (k + 1) := ⟨h2, h1⟩
        rwa [hbot, Subgroup.mem_bot] at this
      exact commutatorElement_eq_one_iff_mul_comm.mp hcomm1
  -- Now work in H := derivedSeries G k and N := derivedSeries G (k + 2)!
  -- Every generator sylow r of H either lies in layer k (centralizes Q), layer k+1 (commutes with Q),
  -- or layer ≥ k+2 (lies in N). Hence Q is central modulo N in H!
  let H := derivedSeries G k
  let N := derivedSeries G (k + 2)
  have hNH : N ≤ H := derivedSeries_antitone G (by omega : k ≤ k + 2)
  let N' : Subgroup H := N.subgroupOf H
  have _ : N'.Normal := Subgroup.normal_subgroupOf
  let π : H →* H ⧸ N' := QuotientGroup.mk' N'
  let Q' : Subgroup H := (d.sylow q).subgroupOf H
  have hQH : d.sylow q ≤ H := hq_le.trans (derivedSeries_antitone G (by omega : k ≤ k + 1))
  have hQ'N : (Q'.map π) ≤ Subgroup.center (H ⧸ N') := by
    rintro _ ⟨⟨y, hyH⟩, hyQ, rfl⟩
    rw [Subgroup.mem_center_iff]
    intro z
    obtain ⟨⟨x, hxH⟩, rfl⟩ := QuotientGroup.mk'_surjective N' z
    -- Show x ∈ {g ∈ H | π(g) * π(y) = π(y) * π(g)} by using H = subProd of primes in H!
    let Z : Subgroup G :=
      { carrier := {g | ∃ hg : g ∈ H, π ⟨g, hg⟩ * π ⟨y, hyH⟩ = π ⟨y, hyH⟩ * π ⟨g, hg⟩}
        mul_mem' := by
          rintro a b ⟨ha, hac⟩ ⟨hb, hbc⟩
          refine ⟨H.mul_mem ha hb, ?_⟩
          have hm : (⟨a * b, H.mul_mem ha hb⟩ : H) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
          rw [hm, map_mul, mul_assoc, hbc, ← mul_assoc, hac, mul_assoc]
        one_mem' := ⟨H.one_mem, by change π 1 * π ⟨y, hyH⟩ = π ⟨y, hyH⟩ * π 1; simp⟩
        inv_mem' := by
          rintro a ⟨ha, hac⟩
          refine ⟨H.inv_mem ha, ?_⟩
          have hi' : (⟨a⁻¹, H.inv_mem ha⟩ : H) = ⟨a, ha⟩⁻¹ := rfl
          rw [hi', map_inv]
          calc (π ⟨a, ha⟩)⁻¹ * π ⟨y, hyH⟩
              = (π ⟨a, ha⟩)⁻¹ * (π ⟨y, hyH⟩ * π ⟨a, ha⟩) * (π ⟨a, ha⟩)⁻¹ := by group
            _ = (π ⟨a, ha⟩)⁻¹ * (π ⟨a, ha⟩ * π ⟨y, hyH⟩) * (π ⟨a, ha⟩)⁻¹ := by rw [← hac]
            _ = π ⟨y, hyH⟩ * (π ⟨a, ha⟩)⁻¹ := by group }
    have hHZ : H ≤ Z := by
      have hH_eq := d.normal_eq_subProd H
      rw [hH_eq]
      apply d.subProd_le_of_forall
      intro p hp
      have hp_mem : p ∈ d.primes := (List.mem_filter.mp hp).1
      have hp_H : d.sylow p ≤ H := of_decide_eq_true (List.mem_filter.mp hp).2
      intro a ha
      refine ⟨hp_H ha, ?_⟩
      by_cases h1 : d.sylow p ≤ derivedSeries G (k + 1)
      · by_cases h2 : d.sylow p ≤ derivedSeries G (k + 2)
        · -- a ∈ N, so π(a) = 1!
          have ha1 : π ⟨a, hp_H ha⟩ = 1 := (QuotientGroup.eq_one_iff _).mpr (h2 ha)
          rw [ha1, one_mul, mul_one]
        · -- p ∈ layerPrimes (k + 1), commutes with Q!
          have hpl : p ∈ d.layerPrimes (k + 1) := (d.mem_layerPrimes_iff (k + 1) p).mpr ⟨hp_mem, h1, h2⟩
          have hcomm : a * y = y * a := d.layerPrimes_commute hpl hq a ha y hyQ
          have hcomm' : (⟨a, hp_H ha⟩ : H) * ⟨y, hyH⟩ = ⟨y, hyH⟩ * ⟨a, hp_H ha⟩ := Subtype.ext hcomm
          rw [← map_mul, ← map_mul, hcomm']
      · -- p ∈ layerPrimes k, centralizes Q!
        have hpl : p ∈ d.layerPrimes k := (d.mem_layerPrimes_iff k p).mpr ⟨hp_mem, hp_H, h1⟩
        have hcomm : y * a = a * y := hcentral p hpl ha y hyQ
        have hcomm' : (⟨a, hp_H ha⟩ : H) * ⟨y, hyH⟩ = ⟨y, hyH⟩ * ⟨a, hp_H ha⟩ := Subtype.ext hcomm.symm
        rw [← map_mul, ← map_mul, hcomm']
    exact (hHZ hxH).2
  -- Q'.map π is a central normal Hall q-subgroup of H ⧸ N'!
  have hQ'map_norm : (Q'.map π).Normal := by
    constructor
    intro a ha g
    have hc := Subgroup.mem_center_iff.mp (hQ'N ha) g
    have : g * a * g⁻¹ = a := by
      calc g * a * g⁻¹ = a * g * g⁻¹ := by rw [hc]
        _ = a := mul_inv_cancel_right a g
    rwa [this]
  have hQ'card : Nat.card (Q'.map π) = Nat.card (d.sylow q) := by
    have hinf : Q' ⊓ N' = ⊥ := by
      rw [eq_bot_iff]
      rintro ⟨x, hxH⟩ ⟨hxQ, hxN⟩
      have hbot : d.sylow q ⊓ N = ⊥ :=
        (d.sylow_inf_normal_eq_bot_or_le N hq_mem).resolve_right (fun hle =>
          hq_nle (by simpa [N] using hle))
      have : x ∈ d.sylow q ⊓ N := ⟨hxQ, hxN⟩
      rw [hbot, Subgroup.mem_bot] at this
      exact Subtype.ext this
    have hinj : Function.Injective ((π.comp Q'.subtype)) := by
      rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      rintro ⟨⟨x, hxH⟩, hxQ⟩ hker
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply] at hker
      have hxN : (⟨x, hxH⟩ : H) ∈ N' := (QuotientGroup.eq_one_iff _).mp hker
      have : (⟨x, hxH⟩ : H) ∈ Q' ⊓ N' := ⟨hxQ, hxN⟩
      rw [hinf, Subgroup.mem_bot] at this
      exact Subtype.ext this
    have h1 : Q'.map π = (π.comp Q'.subtype).range := by
      ext z; simp [Subgroup.mem_map, MonoidHom.mem_range]
    rw [h1]
    have h2 : Nat.card ((π.comp Q'.subtype)).range = Nat.card Q' :=
      Nat.card_congr (Equiv.ofBijective ((π.comp Q'.subtype)).rangeRestrict
        ⟨fun a b h => hinj (congrArg Subtype.val h), ((π.comp Q'.subtype)).rangeRestrict_surjective⟩).symm
    rw [h2]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe hQH).toEquiv
  have hQ'cop : Nat.Coprime (Nat.card (Q'.map π)) (Q'.map π).index := by
    rw [hQ'card]
    -- Show q ∤ (Q'.map π).index since Nat.card (Q'.map π) * index = Nat.card (H ⧸ N') ∣ Nat.card G
    -- and |d.sylow q| is the full q-part of |G|!
    obtain ⟨a, ha1, ha⟩ := (d.elem q hq_mem).card_eq_pow
    rw [ha]
    refine Nat.Coprime.pow_left a ?_
    rw [(d.elem q hq_mem).1.coprime_iff_not_dvd]
    intro hqdvd
    have hmul : Nat.card (d.sylow q) * (Q'.map π).index = Nat.card (H ⧸ N') := by
      rw [← hQ'card]; exact (Q'.map π).card_mul_index
    have hHN_dvd : Nat.card (H ⧸ N') ∣ Nat.card G := by
      have h1 : Nat.card (H ⧸ N') ∣ Nat.card H := by
        rw [← Subgroup.index_eq_card]
        exact ⟨Nat.card N', (by rw [mul_comm]; exact N'.card_mul_index.symm : Nat.card H = N'.index * Nat.card N')⟩
      exact h1.trans (Subgroup.card_subgroup_dvd_card H)
    have hpow_dvd : q ^ (a + 1) ∣ Nat.card G := by
      have : q ^ a * q ∣ Nat.card (H ⧸ N') := by
        rw [← hmul, ha]
        exact Nat.mul_dvd_mul_left (q ^ a) hqdvd
      exact (show q ^ (a + 1) ∣ Nat.card (H ⧸ N') by simpa [pow_succ] using this).trans hHN_dvd
    -- Contradiction: |G| = q^a * (product of coprime orders)
    have hcop_rest : Nat.Coprime (Nat.card (d.sylow q))
        ((d.primes.erase q).map (fun r => Nat.card (d.sylow r))).prod := by
      refine Nat.coprime_list_prod_right_iff.mpr ?_
      intro y hy
      rcases List.mem_map.mp hy with ⟨r, hr, rfl⟩
      have hr_mem : r ∈ d.primes := List.mem_of_mem_erase hr
      have hqr : q ≠ r := fun heq => (List.Nodup.not_mem_erase d.nodup) (heq ▸ hr)
      exact (d.elem q hq_mem).coprime_of_ne (d.elem r hr_mem) hqr
    have hprod_eq : Nat.card G = q ^ a *
        ((d.primes.erase q).map (fun r => Nat.card (d.sylow r))).prod := by
      rw [← ha, d.card_eq]
      have hperm : d.primes.Perm (q :: d.primes.erase q) := List.perm_cons_erase hq_mem
      simpa using (hperm.map (fun r => Nat.card (d.sylow r))).prod_eq
    rw [hprod_eq, pow_succ] at hpow_dvd
    have hq_rest : q ∣ ((d.primes.erase q).map (fun r => Nat.card (d.sylow r))).prod :=
      (Nat.mul_dvd_mul_iff_left (pow_pos (d.elem q hq_mem).1.pos a)).mp hpow_dvd
    rw [ha] at hcop_rest
    exact (d.elem q hq_mem).1.not_dvd_one
      (hcop_rest.gcd_eq_one ▸ Nat.dvd_gcd (dvd_pow_self q (by omega)) hq_rest)
  -- By Schur-Zassenhaus, Q'.map π has a complement L in H ⧸ N'!
  have _ : (Q'.map π).Normal := hQ'map_norm
  obtain ⟨L, hcomp⟩ := Subgroup.exists_right_complement'_of_coprime hQ'cop
  -- Since Q'.map π is central and H ⧸ N' = (Q'.map π) * L, L is NORMAL and (H ⧸ N') ⧸ L ≃ Q'.map π is ABELIAN!
  have hLnorm : L.Normal := by
    constructor
    intro l hl g
    obtain ⟨⟨⟨u, huQ⟩, ⟨v, hvL⟩⟩, rfl⟩ := hcomp.2 g
    have h1 : (u * v) * l * (u * v)⁻¹ = v * l * v⁻¹ := by
      have hu2 : u * (v * l * v⁻¹) = (v * l * v⁻¹) * u :=
        (Subgroup.mem_center_iff.mp (hQ'N huQ) (v * l * v⁻¹)).symm
      calc (u * v) * l * (u * v)⁻¹ = u * (v * l * v⁻¹) * u⁻¹ := by group
        _ = (v * l * v⁻¹) * u * u⁻¹ := by rw [hu2]
        _ = v * l * v⁻¹ := mul_inv_cancel_right _ u
    rw [h1]
    exact L.mul_mem (L.mul_mem hvL hl) (L.inv_mem hvL)
  -- Therefore commutator (H ⧸ N') ≤ L (since every commutator [u1 v1, u2 v2] = [v1, v2] ∈ L!)
  have hcomm_le_L : commutator (H ⧸ N') ≤ L := by
    change ⁅(⊤ : Subgroup (H ⧸ N')), ⊤⁆ ≤ L
    rw [Subgroup.commutator_le]
    intro g1 _ g2 _
    obtain ⟨⟨⟨u1, hu1⟩, ⟨v1, hv1⟩⟩, rfl⟩ := hcomp.2 g1
    obtain ⟨⟨⟨u2, hu2⟩, ⟨v2, hv2⟩⟩, rfl⟩ := hcomp.2 g2
    have hc2 := Subgroup.mem_center_iff.mp (hQ'N hu2)
    have hc1i := Subgroup.mem_center_iff.mp ((Subgroup.center _).inv_mem (hQ'N hu1))
    have hc2i := Subgroup.mem_center_iff.mp ((Subgroup.center _).inv_mem (hQ'N hu2))
    have hce : ⁅u1 * v1, u2 * v2⁆ = ⁅v1, v2⁆ := by
      simp only [commutatorElement_def, mul_inv_rev]
      calc u1 * v1 * (u2 * v2) * (v1⁻¹ * u1⁻¹) * (v2⁻¹ * u2⁻¹)
          = u1 * (v1 * u2) * v2 * v1⁻¹ * u1⁻¹ * v2⁻¹ * u2⁻¹ := by group
        _ = u1 * (u2 * v1) * v2 * v1⁻¹ * u1⁻¹ * v2⁻¹ * u2⁻¹ := by rw [hc2 v1]
        _ = u1 * u2 * (v1 * v2 * v1⁻¹ * u1⁻¹) * v2⁻¹ * u2⁻¹ := by group
        _ = u1 * u2 * (u1⁻¹ * (v1 * v2 * v1⁻¹)) * v2⁻¹ * u2⁻¹ := by rw [hc1i (v1 * v2 * v1⁻¹)]
        _ = (u1 * (u2 * u1⁻¹)) * (v1 * v2 * v1⁻¹ * v2⁻¹ * u2⁻¹) := by group
        _ = (u1 * (u1⁻¹ * u2)) * (u2⁻¹ * (v1 * v2 * v1⁻¹ * v2⁻¹)) := by
              rw [hc1i u2, hc2i (v1 * v2 * v1⁻¹ * v2⁻¹)]
        _ = v1 * v2 * v1⁻¹ * v2⁻¹ := by group
    rw [hce, commutatorElement_def]
    exact L.mul_mem (L.mul_mem (L.mul_mem hv1 hv2) (L.inv_mem hv1)) (L.inv_mem hv2)
  -- Yet Q' ≤ (derivedSeries G (k+1)).subgroupOf H = commutator H, so Q'.map π ≤ commutator (H ⧸ N') ≤ L!
  have hQ'_le_comm : Q'.map π ≤ commutator (H ⧸ N') := by
    have hH1 : (derivedSeries G (k + 1)).subgroupOf H = commutator H := by
      rw [← Subgroup.map_subtype_inj]
      have h1 : ((derivedSeries G (k + 1)).subgroupOf H).map H.subtype = derivedSeries G (k + 1) :=
        Subgroup.map_subgroupOf_eq_of_le (derivedSeries_antitone G (Nat.le_succ k))
      have h2 : (commutator H).map H.subtype = derivedSeries G (k + 1) := by
        change Subgroup.map H.subtype ⁅(⊤ : Subgroup H), ⊤⁆ = derivedSeries G (k + 1)
        rw [Subgroup.map_commutator]
        have htop : (⊤ : Subgroup H).map H.subtype = H := by ext x; simp
        rw [htop, derivedSeries_succ]
      rw [h1, h2]
    have hQ'le : Q' ≤ commutator H := by
      rw [← hH1]
      intro ⟨x, hxH⟩ hxQ
      exact hq_le hxQ
    calc Q'.map π ≤ (commutator H).map π := Subgroup.map_mono hQ'le
      _ ≤ commutator (H ⧸ N') := by
        simpa only [derivedSeries_one] using map_derivedSeries_le_derivedSeries π 1
  -- Thus Q'.map π ≤ (Q'.map π) ⊓ L = ⊥, contradicting |Q'.map π| = |d.sylow q| > 1!
  have hbot : Q'.map π = ⊥ := by
    rw [eq_bot_iff]
    have hdisj : Q'.map π ⊓ L = ⊥ := hcomp.disjoint.eq_bot
    rw [← hdisj]
    exact le_inf le_rfl (hQ'_le_comm.trans hcomm_le_L)
  have hcard1 : Nat.card (d.sylow q) = 1 := by
    rw [← hQ'card, hbot, Subgroup.card_bot]
  exact (d.elem q hq_mem).2.2.2 ((Subgroup.card_eq_one).mp hcard1)

/-- Move any normal Sylow subgroup `d.sylow q` to the end of `d.primes`. -/
def moveNormalToEnd (d : SRData G) {q : ℕ} (hq : q ∈ d.primes) (hnorm : (d.sylow q).Normal) :
    SRData G := by
  let l := d.primes.erase q ++ [q]
  have hperm : l.Perm d.primes := by
    have h1 : (q :: d.primes.erase q).Perm d.primes := (List.perm_cons_erase hq).symm
    have h2 : (d.primes.erase q ++ [q]).Perm (q :: d.primes.erase q) := by
      simp [List.perm_append_singleton]
    exact h2.trans h1
  have hnod : l.Nodup := hperm.nodup_iff.mpr d.nodup
  have hsub_erase : List.Sublist (d.primes.erase q) d.primes := List.erase_sublist
  have hq_not_erase : q ∉ d.primes.erase q := List.Nodup.not_mem_erase d.nodup
  -- Helper: order preservation on d.primes.erase q
  have hidx_mono : ∀ {a b : ℕ} (ha : a < (d.primes.erase q).length)
      (hb : b < (d.primes.erase q).length), a < b →
      ∃ (i j : ℕ) (hi : i < d.primes.length) (hj : j < d.primes.length),
        i < j ∧ d.primes[i] = (d.primes.erase q)[a] ∧ d.primes[j] = (d.primes.erase q)[b] := by
    intro a b ha hb hab
    -- Since d.primes.erase List.Sublist q (d.primes), use List.Sublist.exists_lt_of_lt? Let's prove directly by induction on d.primes!
    have aux : ∀ (xs : List ℕ) (a b : ℕ) (ha : a < (xs.erase q).length)
        (hb : b < (xs.erase q).length), a < b →
        ∃ (i j : ℕ) (hi : i < xs.length) (hj : j < xs.length),
          i < j ∧ xs[i] = (xs.erase q)[a] ∧ xs[j] = (xs.erase q)[b] := by
      intro xs
      induction xs with
      | nil => intro a b ha; simp at ha
      | cons x t ih =>
        intro a b ha hb hab
        by_cases hxq : x = q
        · subst hxq
          simp only [List.erase_cons_head] at ha hb ⊢
          exact ⟨a + 1, b + 1, by simp; omega, by simp; omega, by omega, by simp, by simp⟩
        · have hne : (x == q) = false := beq_false_of_ne hxq
          simp only [List.erase_cons, hne, Bool.false_eq_true, ↓reduceIte] at ha hb ⊢
          cases a with
          | zero =>
            cases b with
            | zero => omega
            | succ b' =>
              have hb' : b' < (t.erase q).length := by simp at hb; omega
              obtain ⟨j', hj', hjb⟩ := List.getElem_of_mem
                (List.mem_of_mem_erase (List.getElem_mem hb'))
              exact ⟨0, j' + 1, by simp, by simp; omega, by omega, by simp, by simpa using hjb⟩
          | succ a' =>
            cases b with
            | zero => omega
            | succ b' =>
              have ha' : a' < (t.erase q).length := by simp at ha; omega
              have hb' : b' < (t.erase q).length := by simp at hb; omega
              obtain ⟨i', j', hi', hj', hij', hia', hjb'⟩ := ih a' b' ha' hb' (by omega)
              exact ⟨i' + 1, j' + 1, by simp; omega, by simp; omega, by omega,
                by simpa using hia', by simpa using hjb'⟩
    exact aux d.primes a b ha hb hab
  refine
    { primes := l
      nodup := hnod
      sylow := d.sylow
      elem := fun p hp => d.elem p (hperm.subset hp)
      normalizes := ?_
      card_eq := by
        rw [d.card_eq]
        exact ((hperm.map (fun p => Nat.card (d.sylow p))).prod_eq).symm
      irred := ?_ }
  · intro i j hi hj hij
    have hlen : l.length = (d.primes.erase q).length + 1 := by simp [l]
    by_cases hj_last : j = (d.primes.erase q).length
    · have hlj : l[j] = q := by
        simp [l, hj_last]
      rw [hlj]
      intro g _
      rw [Subgroup.mem_normalizer_iff]
      intro x
      exact ⟨fun hx => hnorm.conj_mem x hx g, fun hx => by
        have := hnorm.conj_mem (g * x * g⁻¹) hx g⁻¹
        simpa [mul_assoc] using this⟩
    · have hj_lt : j < (d.primes.erase q).length := by omega
      have hi_lt : i < (d.primes.erase q).length := by omega
      have hli : l[i] = (d.primes.erase q)[i] := by simp [l, List.getElem_append_left hi_lt]
      have hlj : l[j] = (d.primes.erase q)[j] := by simp [l, List.getElem_append_left hj_lt]
      rw [hli, hlj]
      obtain ⟨i', j', hi', hj', hij', hia', hjb'⟩ := hidx_mono hi_lt hj_lt hij
      rw [← hia', ← hjb']
      exact d.normalizes hi' hj' hij'
  · intro i hi K hKP hKnorm
    have hlen : l.length = (d.primes.erase q).length + 1 := by simp [l]
    by_cases hi_last : i = (d.primes.erase q).length
    · have hli : l[i] = q := by simp [l, hi_last]
      rw [hli] at hKP ⊢
      obtain ⟨k, hk, hkq⟩ := List.getElem_of_mem hq
      rw [← hkq] at hKP ⊢
      apply d.irred k hk K hKP
      intro j hj hjk
      have hpj_ne : d.primes[j] ≠ q := fun heq => by
        have : j = k := (d.nodup.getElem_inj_iff).mp (heq.trans hkq.symm)
        omega
      have hpj_mem : d.primes[j] ∈ d.primes.erase q :=
        (List.mem_erase_of_ne hpj_ne).mpr (List.getElem_mem hj)
      obtain ⟨j', hj', hj'eq⟩ := List.getElem_of_mem hpj_mem
      have hj'_l : j' < l.length := by omega
      have hlj' : l[j'] = d.primes[j] := by
        rw [List.getElem_append_left hj', hj'eq]
      rw [← hlj']
      exact hKnorm j' hj'_l (by omega)
    · have hi_lt : i < (d.primes.erase q).length := by omega
      have hli : l[i] = (d.primes.erase q)[i] := by simp [l, List.getElem_append_left hi_lt]
      rw [hli] at hKP ⊢
      have hpi_mem : (d.primes.erase q)[i] ∈ d.primes :=
        List.mem_of_mem_erase (List.getElem_mem hi_lt)
      obtain ⟨i', hi', hi'eq⟩ := List.getElem_of_mem hpi_mem
      rw [← hi'eq] at hKP ⊢
      apply d.irred i' hi' K hKP
      intro j hj hji'
      by_cases hjq : d.primes[j] = q
      · -- q is normal AND precedes i', so [Q, P_{i'}] ≤ Q ⊓ P_{i'} = ⊥; Q centralizes P_{i'}, hence normalizes K!
        rw [hjq]
        have hpi_ne_q : q ≠ d.primes[i'] := by
          intro heq
          have h1 : (d.primes.erase q)[i] ∈ d.primes.erase q := List.getElem_mem hi_lt
          have h2 : (d.primes.erase q)[i] = q := (heq.trans hi'eq).symm
          rw [h2] at h1
          exact hq_not_erase h1
        have hinf : d.sylow q ⊓ d.sylow d.primes[i'] = ⊥ :=
          (d.elem q hq).inf_eq_bot_of_ne (d.elem d.primes[i'] (List.getElem_mem hi')) hpi_ne_q
        intro g hg
        rw [Subgroup.mem_normalizer_iff]
        have hcomm : ∀ x ∈ d.sylow d.primes[i'], g * x * g⁻¹ = x := by
          intro x hx
          have h1 : ⁅g, x⁆ ∈ d.sylow q := by
            have hxg : x * g⁻¹ * x⁻¹ ∈ d.sylow q := hnorm.conj_mem g⁻¹ ((d.sylow q).inv_mem hg) x
            have : ⁅g, x⁆ = g * (x * g⁻¹ * x⁻¹) := by simp [commutatorElement_def, mul_assoc]
            rw [this]; exact (d.sylow q).mul_mem hg hxg
          have h2 : ⁅g, x⁆ ∈ d.sylow d.primes[i'] := by
            have hgx : g * x * g⁻¹ ∈ d.sylow d.primes[i'] := by
              have hn := d.normalizes hj hi' hji'
              rw [hjq] at hn
              exact (Subgroup.mem_normalizer_iff.mp (hn hg) x).mp hx
            have : ⁅g, x⁆ = (g * x * g⁻¹) * x⁻¹ := by simp [commutatorElement_def, mul_assoc]
            rw [this]; exact (d.sylow d.primes[i']).mul_mem hgx ((d.sylow d.primes[i']).inv_mem hx)
          have h3 : ⁅g, x⁆ = 1 := by
            have : ⁅g, x⁆ ∈ d.sylow q ⊓ d.sylow d.primes[i'] := ⟨h1, h2⟩
            rwa [hinf, Subgroup.mem_bot] at this
          have hc := commutatorElement_eq_one_iff_mul_comm.mp h3
          calc g * x * g⁻¹ = x * g * g⁻¹ := by rw [hc]
            _ = x := mul_inv_cancel_right x g
        intro x
        constructor
        · intro hx; rw [hcomm x (hKP hx)]; exact hx
        · intro hgx
          have hxP : x ∈ d.sylow d.primes[i'] := by
            have hgxP : g * x * g⁻¹ ∈ d.sylow d.primes[i'] := hKP hgx
            have hn := d.normalizes hj hi' hji'
            rw [hjq] at hn
            exact (Subgroup.mem_normalizer_iff.mp (hn hg) x).mpr hgxP
          rwa [hcomm x hxP] at hgx
      · -- d.primes[j] ∈ d.primes.erase q and appears strictly before i!
        have hpj_mem : d.primes[j] ∈ d.primes.erase q :=
          (List.mem_erase_of_ne hjq).mpr (List.getElem_mem hj)
        obtain ⟨j', hj', hj'eq⟩ := List.getElem_of_mem hpj_mem
        have hj'lt_i : j' < i := by
          by_contra hge
          have hle : i ≤ j' := Nat.le_of_not_lt hge
          rcases eq_or_lt_of_le hle with rfl | hilt
          · have : d.primes[i'] = d.primes[j] := hi'eq.trans hj'eq
            have : i' = j := (d.nodup.getElem_inj_iff).mp this
            omega
          · obtain ⟨a, b, ha, hb, hab, haeq, hbeq⟩ := hidx_mono hi_lt hj' hilt
            have ha_eq : a = i' := (d.nodup.getElem_inj_iff).mp (haeq.trans hi'eq.symm)
            have hb_eq : b = j := (d.nodup.getElem_inj_iff).mp (hbeq.trans hj'eq)
            omega
        have hj'_l : j' < l.length := by omega
        have hlj' : l[j'] = d.primes[j] := by rw [List.getElem_append_left hj', hj'eq]
        rw [← hlj']
        exact hKnorm j' hj'_l hj'lt_i

end SRData

/-- Every finite solvable group `G` contains a `σ`-reduced subgroup `U ≤ G` with
the exact same set of prime divisors `(Nat.card U).primeFactors = (Nat.card G).primeFactors`. -/
theorem exists_srData_subgroup :
    ∀ (n : ℕ) (G : Type) [Group G] [Finite G] [Group.IsSolvable G],
      Nat.card G = n →
      ∃ (U : Subgroup G), (Nat.card U).primeFactors = (Nat.card G).primeFactors ∧
        Nonempty (SRData U) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ _ hcard
    by_cases h1 : Nat.card G ≤ 1
    · have hG1 : Nat.card G = 1 := by have := Nat.card_pos (α := G); omega
      refine ⟨⊥, by rw [Subgroup.card_bot, hG1], ⟨{
        primes := []
        nodup := List.nodup_nil
        sylow := fun _ => ⊥
        elem := fun _ h => by cases h
        normalizes := fun hi => by simp at hi
        card_eq := by simp
        irred := fun _ hi => by simp at hi
      }⟩⟩
    · have h1gt : 1 < Nat.card G := Nat.lt_of_not_ge h1
      obtain ⟨p, M, hMn, hMel, _⟩ := exists_min_normal_elemAbelian G h1gt
      have _ : M.Normal := hMn
      by_cases hp_quot : p ∣ Nat.card (G ⧸ M)
      · -- Case 1: p ∣ |G/M|, so |K ⊔ M| < |G| for a Hall p'-subgroup K!
        obtain ⟨K, hKhall⟩ := exists_hall_pi (fun q => q ≠ p) (Nat.card G) G rfl
        have hKnormM : K ≤ normSub M := fun g _ => by
          rw [Subgroup.mem_normalizer_iff]
          intro x
          exact ⟨fun hx => hMn.conj_mem x hx g, fun hx => by
            have := hMn.conj_mem (g * x * g⁻¹) hx g⁻¹; simpa [mul_assoc] using this⟩
        have hcop : Nat.Coprime (Nat.card K) (Nat.card M) := by
          obtain ⟨a, _, ha⟩ := hMel.card_eq_pow
          rw [ha]
          refine Nat.Coprime.pow_right a ?_
          rw [Nat.coprime_comm, hMel.1.coprime_iff_not_dvd]
          intro hpK
          exact hKhall.1 p hMel.1 hpK rfl
        have hKM_card : Nat.card ↥(K ⊔ M : Subgroup G) = Nat.card K * Nat.card M :=
          card_sup_of_normalizes_coprime hKnormM hcop
        have hKM_lt : Nat.card ↥(K ⊔ M : Subgroup G) < n := by
          rw [hKM_card, ← hcard]
          -- Since K is Hall p', K.index is a p-power; Nat.card G = |K| * K.index = |M| * |G ⧸ M|
          -- and p ∣ |G ⧸ M| implies |M| < K.index!
          have h1' : Nat.card K * K.index = Nat.card G := K.card_mul_index
          have h2' : Nat.card M * Nat.card (G ⧸ M) = Nat.card G := by
            rw [← Subgroup.index_eq_card]; exact M.card_mul_index
          have hM_lt_idx : Nat.card M < K.index := by
            -- Nat.card M * p ∣ Nat.card G, and gcd(Nat.card M * p, Nat.card K) = 1, so Nat.card M * p ∣ K.index!
            have hMp_dvd : Nat.card M * p ∣ Nat.card G := by
              rw [← h2']; exact Nat.mul_dvd_mul_left _ hp_quot
            have hcop_Mp : Nat.Coprime (Nat.card M * p) (Nat.card K) := by
              refine Nat.Coprime.mul_left hcop.symm ?_
              rw [hMel.1.coprime_iff_not_dvd]
              intro hpK; exact hKhall.1 p hMel.1 hpK rfl
            rw [← h1'] at hMp_dvd
            have hdvd_idx : Nat.card M * p ∣ K.index :=
              hcop_Mp.dvd_of_dvd_mul_left hMp_dvd
            have hidx_pos : 0 < K.index := Nat.pos_of_ne_zero (by
              intro h0; rw [h0, mul_zero] at h1'; exact (Nat.card_pos (α := G)).ne' h1'.symm)
            have hle := Nat.le_of_dvd hidx_pos hdvd_idx
            have hp2 := hMel.1.two_le
            have hMpos : 0 < Nat.card M := Nat.card_pos
            nlinarith
          rw [← h1']
          exact Nat.mul_lt_mul_of_pos_left hM_lt_idx Nat.card_pos
        have hKM_pf : (Nat.card ↥(K ⊔ M : Subgroup G)).primeFactors = (Nat.card G).primeFactors := by
          ext q
          simp only [Nat.mem_primeFactors, ne_eq, Nat.card_pos.ne', not_false_eq_true, and_true]
          constructor
          · rintro ⟨hq, hqdvd⟩
            exact ⟨hq, hqdvd.trans (Subgroup.card_subgroup_dvd_card _)⟩
          · rintro ⟨hq, hqdvd⟩
            refine ⟨hq, ?_⟩
            rw [hKM_card]
            by_cases hqp : q = p
            · subst hqp
              obtain ⟨a, ha1, ha⟩ := hMel.card_eq_pow
              exact (show q ∣ Nat.card M by rw [ha]; exact dvd_pow_self q (by omega)).trans
                (dvd_mul_left _ _)
            · have hnotidx : ¬ q ∣ K.index := fun h => hKhall.2 q hq h hqp
              rw [← K.card_mul_index] at hqdvd
              have hqK : q ∣ Nat.card K := (hq.dvd_mul.mp hqdvd).resolve_right hnotidx
              exact hqK.trans (dvd_mul_right _ _)
        obtain ⟨U', hU'pf, ⟨dU'⟩⟩ := ih (Nat.card ↥(K ⊔ M : Subgroup G)) hKM_lt ↥(K ⊔ M : Subgroup G) rfl
        let U : Subgroup G := U'.map (K ⊔ M).subtype
        let e : U' ≃* U := U'.equivMapOfInjective (K ⊔ M).subtype Subtype.val_injective
        refine ⟨U, ?_, ⟨?_⟩⟩
        · rw [← Nat.card_congr e.toEquiv, hU'pf, hKM_pf]
        · exact
            { primes := dU'.primes
              nodup := dU'.nodup
              sylow := fun q => (dU'.sylow q).map e.toMonoidHom
              elem := fun q hq => by
                have hel := dU'.elem q hq
                refine ⟨hel.1, ?_, ?_, ?_⟩
                · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
                  rw [← map_mul, ← map_mul, hel.2.1 a ha b hb]
                · rintro _ ⟨a, ha, rfl⟩
                  rw [← map_pow, hel.2.2.1 a ha, map_one]
                · intro hbot
                  apply hel.2.2.2
                  rw [eq_bot_iff]
                  intro a ha
                  have : e a ∈ (⊥ : Subgroup U) := hbot ▸ Subgroup.mem_map_of_mem _ ha
                  rw [Subgroup.mem_bot] at this
                  exact e.injective (this.trans (map_one e).symm)
              normalizes := fun hi hj hij => by
                rintro _ ⟨a, ha, rfl⟩
                rw [Subgroup.mem_normalizer_iff]
                intro x
                obtain ⟨b, rfl⟩ := e.surjective x
                have hn := Subgroup.mem_normalizer_iff.mp (dU'.normalizes hi hj hij ha) b
                have hconj : e.toMonoidHom a * e b * (e.toMonoidHom a)⁻¹ = e (a * b * a⁻¹) := by
                  simp [map_mul, map_inv]
                rw [hconj]
                simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, e.injective.eq_iff, exists_eq_right]
                exact hn
              card_eq := by
                rw [← Nat.card_congr e.toEquiv, dU'.card_eq]
                congr 1
                apply List.map_congr_left
                intro q _
                exact Nat.card_congr ((dU'.sylow q).equivMapOfInjective e.toMonoidHom e.injective).toEquiv
              irred := fun i hi K0 hK0 hK0norm => by
                let K1 : Subgroup U' := K0.comap e.toMonoidHom
                have hK1le : K1 ≤ dU'.sylow dU'.primes[i] := by
                  intro x hx
                  have : e x ∈ (dU'.sylow dU'.primes[i]).map e.toMonoidHom := hK0 hx
                  rcases this with ⟨y, hy, hyx⟩
                  exact e.injective hyx ▸ hy
                have hK1norm : ∀ (j : ℕ) (hj : j < dU'.primes.length), j < i →
                    dU'.sylow dU'.primes[j] ≤ normSub K1 := by
                  intro j hj hji a ha
                  rw [Subgroup.mem_normalizer_iff]
                  intro b
                  have hn := Subgroup.mem_normalizer_iff.mp
                    (hK0norm j hj hji (Subgroup.mem_map_of_mem _ ha)) (e b)
                  have hconj : e.toMonoidHom a * e b * (e.toMonoidHom a)⁻¹ = e (a * b * a⁻¹) := by
                    simp [map_mul, map_inv]
                  rw [hconj] at hn
                  exact hn
                rcases dU'.irred i hi K1 hK1le hK1norm with hbot | heq
                · left
                  rw [eq_bot_iff]
                  intro x hx
                  obtain ⟨a, rfl⟩ := e.surjective x
                  have : a ∈ K1 := hx
                  rw [hbot, Subgroup.mem_bot] at this
                  rw [this, map_one]; exact Subgroup.one_mem _
                · right
                  apply le_antisymm hK0
                  rintro _ ⟨a, ha, rfl⟩
                  have : a ∈ K1 := heq ▸ ha
                  exact this }
      · -- Case 2: p ∤ |G/M|, so M is a normal Hall p-subgroup; G = L ⋉ M!
        have hcop : Nat.Coprime (Nat.card M) M.index := by
          obtain ⟨a, _, ha⟩ := hMel.card_eq_pow
          rw [ha, Subgroup.index_eq_card]
          exact Nat.Coprime.pow_left a (hMel.1.coprime_iff_not_dvd.mpr hp_quot)
        obtain ⟨L, hcomp⟩ := Subgroup.exists_right_complement'_of_coprime hcop
        have hLlt : Nat.card L < n := by
          have h1' := hcomp.card_mul_card
          rw [hcard] at h1'
          have hMgt : 1 < Nat.card M := by
            obtain ⟨a, ha1, ha⟩ := hMel.card_eq_pow
            rw [ha]; exact one_lt_pow₀ hMel.1.one_lt (by omega)
          rw [← h1']
          exact lt_mul_of_one_lt_left Nat.card_pos hMgt
        obtain ⟨U0', hU0'pf, ⟨dU0'⟩⟩ := ih (Nat.card L) hLlt L rfl
        let U0 : Subgroup G := U0'.map L.subtype
        have hU0_card : Nat.card U0 = Nat.card U0' :=
          Nat.card_congr (U0'.equivMapOfInjective L.subtype Subtype.val_injective).symm.toEquiv
        -- Pick a minimal nontrivial U0-invariant subgroup M0 ≤ M!
        let _ := Fintype.ofFinite G
        have hMne : (Finset.univ.filter (fun K : Subgroup G =>
            K ≤ M ∧ U0 ≤ normSub K ∧ K ≠ ⊥)).Nonempty := by
          refine ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, ?_, hMel.2.2.2⟩⟩
          intro g _
          rw [Subgroup.mem_normalizer_iff]
          intro x
          exact ⟨fun hx => hMn.conj_mem x hx g, fun hx => by
            have := hMn.conj_mem (g * x * g⁻¹) hx g⁻¹; simpa [mul_assoc] using this⟩
        obtain ⟨M0, hM0mem, hM0min⟩ := Finset.exists_min_image _ (fun K : Subgroup G => Nat.card K) hMne
        obtain ⟨hM0M, hU0normM0, hM0ne⟩ := (Finset.mem_filter.mp hM0mem).2
        have hM0_atom : ∀ K : Subgroup G, K ≤ M0 → U0 ≤ normSub K → K = ⊥ ∨ K = M0 := by
          intro K hKM0 hKn
          by_cases hKb : K = ⊥
          · exact Or.inl hKb
          · right
            have hKmem : K ∈ Finset.univ.filter (fun K : Subgroup G =>
                K ≤ M ∧ U0 ≤ normSub K ∧ K ≠ ⊥) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hKM0.trans hM0M, hKn, hKb⟩
            exact Subgroup.eq_of_le_of_card_ge hKM0 (hM0min K hKmem)
        have hM0el : IsElemAbelian p M0 :=
          ⟨hMel.1, fun x hx y hy => hMel.2.1 x (hM0M hx) y (hM0M hy),
            fun x hx => hMel.2.2.1 x (hM0M hx), hM0ne⟩
        have hU0_cop_M0 : Nat.Coprime (Nat.card U0) (Nat.card M0) := by
          have h1' : Nat.card U0 ∣ Nat.card L := by
            rw [hU0_card]; exact Subgroup.card_subgroup_dvd_card U0'
          have h2' : Nat.card M0 ∣ Nat.card M := Subgroup.card_dvd_of_le hM0M
          have hLM : Nat.Coprime (Nat.card L) (Nat.card M) := by
            have hidx : Nat.card L = M.index := by
              have h1 := hcomp.card_mul_card
              have h2 := M.card_mul_index
              exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (h1.trans h2.symm)
            rw [hidx]; exact hcop.symm
          exact (hLM.coprime_dvd_left h1').coprime_dvd_right h2'
        let U : Subgroup G := U0 ⊔ M0
        have hUcard : Nat.card U = Nat.card U0 * Nat.card M0 :=
          card_sup_of_normalizes_coprime hU0normM0 hU0_cop_M0
        have hUpf : (Nat.card U).primeFactors = (Nat.card G).primeFactors := by
          have h1' := hcomp.card_mul_card
          rw [hUcard, Nat.primeFactors_mul Nat.card_pos.ne' Nat.card_pos.ne',
            hU0_card, hU0'pf, hM0el.primeFactors_eq, ← h1',
            Nat.primeFactors_mul Nat.card_pos.ne' Nat.card_pos.ne', hMel.primeFactors_eq,
            Finset.union_comm]
        -- Transport dU0' into U and append p with M0.subgroupOf U!
        have hp_not_U0' : p ∉ dU0'.primes := by
          intro hp_in
          have h1 : p ∈ (Nat.card U0').primeFactors := by
            rw [dU0'.primeFactors_eq]; exact List.mem_toFinset.mpr hp_in
          rw [hU0'pf] at h1
          have hpdvdL : p ∣ Nat.card L := (Nat.mem_primeFactors.mp h1).2.1
          have hidx : Nat.card L = M.index := by
            have hc1 := hcomp.card_mul_card
            have hc2 := M.card_mul_index
            exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (hc1.trans hc2.symm)
          rw [hidx, Subgroup.index_eq_card] at hpdvdL
          exact hp_quot hpdvdL
        let emb : U0' →* U :=
          { toFun := fun x => ⟨x.1.1, Subgroup.mem_sup_left ⟨x.1, x.2, rfl⟩⟩
            map_one' := rfl
            map_mul' := fun _ _ => rfl }
        have hemb_inj : Function.Injective emb := fun a b h =>
          Subtype.ext (Subtype.ext (congrArg (fun z : U => z.1) h))
        let M0' : Subgroup U := M0.subgroupOf U
        let syl : ℕ → Subgroup U := fun q => if q = p then M0' else (dU0'.sylow q).map emb
        have hsyl_of_ne : ∀ q ≠ p, syl q = (dU0'.sylow q).map emb := fun q hq => if_neg hq
        have hsyl_p : syl p = M0' := if_pos rfl
        have hM0'card : Nat.card M0' = Nat.card M0 :=
          Nat.card_congr (Subgroup.subgroupOfEquivOfLe le_sup_right).toEquiv
        refine ⟨U, hUpf, ⟨{
          primes := dU0'.primes ++ [p]
          nodup := List.nodup_append.mpr ⟨dU0'.nodup, List.nodup_singleton p,
            fun a ha b hb => by rw [List.mem_singleton.mp hb]; exact fun heq => hp_not_U0' (heq ▸ ha)⟩
          sylow := syl
          elem := fun q hq => by
            rcases List.mem_append.mp hq with hq0 | hqp
            · have hne : q ≠ p := fun heq => hp_not_U0' (heq ▸ hq0)
              rw [hsyl_of_ne q hne]
              have hel := dU0'.elem q hq0
              refine ⟨hel.1, ?_, ?_, ?_⟩
              · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
                rw [← map_mul, ← map_mul, hel.2.1 a ha b hb]
              · rintro _ ⟨a, ha, rfl⟩
                rw [← map_pow, hel.2.2.1 a ha, map_one]
              · intro hbot
                apply hel.2.2.2
                rw [eq_bot_iff]
                intro a ha
                have : emb a ∈ (⊥ : Subgroup U) := hbot ▸ Subgroup.mem_map_of_mem _ ha
                rw [Subgroup.mem_bot] at this
                exact hemb_inj (this.trans (map_one emb).symm)
            · rw [List.mem_singleton.mp hqp, hsyl_p]
              refine ⟨hM0el.1, fun x hx y hy => Subtype.ext (hM0el.2.1 x.1 hx y.1 hy),
                fun x hx => Subtype.ext (hM0el.2.2.1 x.1 hx), ?_⟩
              intro hbot
              apply hM0el.2.2.2
              rw [eq_bot_iff]
              intro x hx
              have : (⟨x, Subgroup.mem_sup_right hx⟩ : U) ∈ M0' := hx
              rw [hbot, Subgroup.mem_bot] at this
              exact congrArg Subtype.val this
          normalizes := fun {i j} hi hj hij => by
            have hlen : (dU0'.primes ++ [p]).length = dU0'.primes.length + 1 := by simp
            have hi_lt : i < dU0'.primes.length := by omega
            have hpi : (dU0'.primes ++ [p])[i] = dU0'.primes[i] := List.getElem_append_left hi_lt
            have hpi_ne : dU0'.primes[i] ≠ p := fun heq => hp_not_U0' (heq ▸ List.getElem_mem hi_lt)
            rw [hpi, hsyl_of_ne _ hpi_ne]
            by_cases hj_last : j = dU0'.primes.length
            · have hpj : (dU0'.primes ++ [p])[j] = p := by simp [hj_last]
              rw [hpj, hsyl_p]
              rintro _ ⟨a, _, rfl⟩
              rw [Subgroup.mem_normalizer_iff]
              intro x
              have haU0 : a.1.1 ∈ U0 := ⟨a.1, a.2, rfl⟩
              exact Subgroup.mem_normalizer_iff.mp (hU0normM0 haU0) x.1
            · have hj_lt : j < dU0'.primes.length := by omega
              have hpj : (dU0'.primes ++ [p])[j] = dU0'.primes[j] := List.getElem_append_left hj_lt
              have hpj_ne : dU0'.primes[j] ≠ p := fun heq => hp_not_U0' (heq ▸ List.getElem_mem hj_lt)
              rw [hpj, hsyl_of_ne _ hpj_ne]
              rintro _ ⟨a, ha, rfl⟩
              rw [Subgroup.mem_normalizer_iff]
              intro x
              have hn := Subgroup.mem_normalizer_iff.mp (dU0'.normalizes hi_lt hj_lt hij ha)
              constructor
              · rintro ⟨b, hb, rfl⟩
                exact ⟨a * b * a⁻¹, (hn b).mp hb, by simp [map_mul, map_inv]⟩
              · rintro ⟨b, hb, hbx⟩
                have hconj : x = emb (a⁻¹ * b * a) := by
                  have h1 : emb a * x * (emb a)⁻¹ = emb b := hbx.symm
                  calc x = (emb a)⁻¹ * (emb a * x * (emb a)⁻¹) * emb a := by group
                    _ = (emb a)⁻¹ * emb b * emb a := by rw [h1]
                    _ = emb (a⁻¹ * b * a) := by simp [map_mul, map_inv]
                have hb' : a⁻¹ * b * a ∈ dU0'.sylow dU0'.primes[j] := by
                  have := (hn (a⁻¹ * b * a)).mpr (by simpa [mul_assoc] using hb)
                  exact this
                exact ⟨a⁻¹ * b * a, hb', hconj.symm⟩
          card_eq := by
            rw [hUcard, hU0_card, dU0'.card_eq, List.map_append, List.prod_append,
              List.map_singleton, List.prod_singleton, hsyl_p, hM0'card]
            congr 1
            congr 1
            apply List.map_congr_left
            intro q hq
            have hne : q ≠ p := fun heq => hp_not_U0' (heq ▸ hq)
            rw [hsyl_of_ne q hne]
            exact Nat.card_congr ((dU0'.sylow q).equivMapOfInjective emb hemb_inj).toEquiv
          irred := fun i hi K0 hK0 hK0norm => by
            have hlen : (dU0'.primes ++ [p]).length = dU0'.primes.length + 1 := by simp
            by_cases hi_last : i = dU0'.primes.length
            · have hpi : (dU0'.primes ++ [p])[i] = p := by simp [hi_last]
              rw [hpi, hsyl_p] at hK0 ⊢
              let K : Subgroup G := K0.map U.subtype
              have hKM0 : K ≤ M0 := by
                rintro _ ⟨x, hx, rfl⟩; exact hK0 hx
              have hU0_norm_K : U0 ≤ normSub K := by
                -- U0 = subProd of dU0'.primes mapped into G!
                have hU0_eq : (⊤ : Subgroup U0').map emb ≤ normSub K0 := by
                  rw [← dU0'.subProd_primes_eq_top]
                  rintro _ ⟨x, hx, rfl⟩
                  -- Show dU0'.subProd dU0'.primes ≤ normSub K0.comap emb
                  have hle : dU0'.subProd dU0'.primes ≤ (normSub K0).comap emb := by
                    apply dU0'.subProd_le_of_forall
                    intro q hq
                    obtain ⟨j, hj, hjq⟩ := List.getElem_of_mem hq
                    have hj_ne : q ≠ p := fun heq => hp_not_U0' (heq ▸ hq)
                    have hj_l : j < (dU0'.primes ++ [p]).length := by omega
                    have hlj : (dU0'.primes ++ [p])[j] = q := by
                      rw [List.getElem_append_left hj, hjq]
                    intro a ha
                    have hmem : emb a ∈ syl (dU0'.primes ++ [p])[j] := by
                      rw [hlj, hsyl_of_ne q hj_ne]
                      exact Subgroup.mem_map_of_mem _ ha
                    exact hK0norm j hj_l (by omega) hmem
                  exact hle hx
                rintro _ ⟨x, hx, rfl⟩
                have hmem : emb ⟨x, hx⟩ ∈ normSub K0 :=
                  hU0_eq (Subgroup.mem_map_of_mem _ (Subgroup.mem_top (⟨x, hx⟩ : U0')))
                rw [Subgroup.mem_normalizer_iff] at hmem ⊢
                intro y
                constructor
                · rintro ⟨z, hz, rfl⟩
                  exact ⟨emb ⟨x, hx⟩ * z * (emb ⟨x, hx⟩)⁻¹, (hmem z).mp hz, rfl⟩
                · rintro ⟨z, hz, hzy⟩
                  have hz' : (emb ⟨x, hx⟩)⁻¹ * z * emb ⟨x, hx⟩ ∈ K0 :=
                    (hmem ((emb ⟨x, hx⟩)⁻¹ * z * emb ⟨x, hx⟩)).mpr (by simpa [mul_assoc] using hz)
                  refine ⟨(emb ⟨x, hx⟩)⁻¹ * z * emb ⟨x, hx⟩, hz', ?_⟩
                  have h1 : x.1 * y * x.1⁻¹ = z.1 := hzy.symm
                  calc x.1⁻¹ * z.1 * x.1 = x.1⁻¹ * (x.1 * y * x.1⁻¹) * x.1 := by rw [h1]
                    _ = y := by group
              rcases hM0_atom K hKM0 hU0_norm_K with hKbot | hKeq
              · left
                rw [eq_bot_iff]
                intro x hx
                have : x.1 ∈ K := Subgroup.mem_map_of_mem _ hx
                rw [hKbot, Subgroup.mem_bot] at this
                exact Subtype.ext this
              · right
                apply le_antisymm hK0
                intro x hx
                have : x.1 ∈ K := hKeq ▸ hx
                rcases this with ⟨y, hy, hyx⟩
                exact Subtype.ext hyx ▸ hy
            · have hi_lt : i < dU0'.primes.length := by omega
              have hpi : (dU0'.primes ++ [p])[i] = dU0'.primes[i] := List.getElem_append_left hi_lt
              have hpi_ne : dU0'.primes[i] ≠ p := fun heq => hp_not_U0' (heq ▸ List.getElem_mem hi_lt)
              rw [hpi, hsyl_of_ne _ hpi_ne] at hK0 ⊢
              let K1 : Subgroup U0' := K0.comap emb
              have hK1le : K1 ≤ dU0'.sylow dU0'.primes[i] := by
                intro x hx
                rcases hK0 hx with ⟨y, hy, hyx⟩
                exact hemb_inj hyx ▸ hy
              have hK1norm : ∀ (j : ℕ) (hj : j < dU0'.primes.length), j < i →
                  dU0'.sylow dU0'.primes[j] ≤ normSub K1 := by
                intro j hj hji a ha
                have hj_ne : dU0'.primes[j] ≠ p := fun heq => hp_not_U0' (heq ▸ List.getElem_mem hj)
                have hj_l : j < (dU0'.primes ++ [p]).length := by omega
                have hlj : (dU0'.primes ++ [p])[j] = dU0'.primes[j] := List.getElem_append_left hj
                have ha' : emb a ∈ syl (dU0'.primes ++ [p])[j] := by
                  rw [hlj, hsyl_of_ne _ hj_ne]
                  exact Subgroup.mem_map_of_mem _ ha
                rw [Subgroup.mem_normalizer_iff]
                intro b
                have hn := Subgroup.mem_normalizer_iff.mp (hK0norm j hj_l hji ha') (emb b)
                have hconj : emb a * emb b * (emb a)⁻¹ = emb (a * b * a⁻¹) := by
                  rw [← map_inv, ← map_mul, ← map_mul]
                rw [hconj] at hn
                exact hn
              rcases dU0'.irred i hi_lt K1 hK1le hK1norm with hbot | heq
              · left
                rw [eq_bot_iff]
                intro x hx
                rcases hK0 hx with ⟨a, _, rfl⟩
                have : a ∈ K1 := hx
                rw [hbot, Subgroup.mem_bot] at this
                rw [this, map_one]; exact Subgroup.one_mem _
              · right
                apply le_antisymm hK0
                rintro _ ⟨a, ha, rfl⟩
                exact (show a ∈ K1 from heq.symm ▸ ha)
        }⟩⟩


/- Section 3: ZMod p-vector space on elementary abelian subgroups, coprime action decomposition,
and the Frobenius Rank Lemma (Lemma 7 of Jabara-Keller / Keller 1995) -/

abbrev IsElemAbelian.toCommGroup {G : Type*} [Group G] {p : ℕ} {P : Subgroup G}
    (hP : IsElemAbelian p P) : CommGroup P :=
  { (inferInstance : Group P) with mul_comm := fun a b => Subtype.ext (hP.2.1 a.1 a.2 b.1 b.2) }

lemma nsmul_mod_eq {p : ℕ} {V : Type*} [AddCommGroup V] (hpow : ∀ v : V, p • v = 0)
    (n : ℕ) (v : V) : (n % p) • v = n • v := by
  have hdiv := Nat.div_add_mod n p
  conv_rhs => rw [← hdiv]
  rw [add_nsmul, mul_nsmul, hpow, smul_zero, zero_add]

abbrev zmodModuleOfPow {p : ℕ} (hp : p.Prime) {V : Type*} [AddCommGroup V]
    (hpow : ∀ v : V, p • v = 0) : Module (ZMod p) V :=
  let _ : Fact p.Prime := ⟨hp⟩
  { smul := fun c v => c.val • v
    one_smul := fun v => by
      change (1 : ZMod p).val • v = v
      rw [ZMod.val_one, one_nsmul]
    mul_smul := fun a b v => by
      change (a * b).val • v = a.val • (b.val • v)
      rw [ZMod.val_mul, nsmul_mod_eq hpow, mul_comm a.val b.val, mul_nsmul]
    smul_zero := fun a => nsmul_zero a.val
    smul_add := fun a x y => nsmul_add x y a.val
    add_smul := fun a b v => by
      change (a + b).val • v = a.val • v + b.val • v
      rw [ZMod.val_add, nsmul_mod_eq hpow, add_nsmul]
    zero_smul := fun v => by
      change (0 : ZMod p).val • v = 0
      rw [ZMod.val_zero, zero_nsmul] }

/-- Conjugation automorphism on `Q` induced by an element of `normSub Q`. -/
def conjAuto {G : Type*} [Group G] (Q : Subgroup G) (g : normSub Q) : Q →* Q where
  toFun x := ⟨g.1 * x.1 * g.1⁻¹, (Subgroup.mem_normalizer_iff.mp g.2 x.1).mp x.2⟩
  map_one' := by ext; simp
  map_mul' x y := by ext; simp only [Subgroup.coe_mul]; group

lemma conjAuto_one {G : Type*} [Group G] (Q : Subgroup G) (x : Q) :
    conjAuto Q 1 x = x := by
  ext; simp [conjAuto]

lemma conjAuto_mul {G : Type*} [Group G] (Q : Subgroup G) (g₁ g₂ : normSub Q) (x : Q) :
    conjAuto Q (g₁ * g₂) x = conjAuto Q g₁ (conjAuto Q g₂ x) := by
  ext; simp [conjAuto, mul_assoc]

/-- Conjugation by `g ∈ normSub Q` as a `ZMod q`-linear endomorphism of `Additive Q`. -/
def conjLin {G : Type*} [Group G] {q : ℕ} (Q : Subgroup G) [cQ : CommGroup Q]
    [Module (ZMod q) (Additive Q)]
    (hsmul : ∀ (c : ZMod q) (v : Additive Q), c • v = c.val • v)
    (hcQ_mul : cQ.toMul = Q.toGroup.toMul)
    (g : normSub Q) : Module.End (ZMod q) (Additive Q) where
  toFun v := Additive.ofMul (conjAuto Q g (Additive.toMul v))
  map_add' x y := Additive.toMul.injective (by
    simp only [toMul_add, toMul_ofMul]
    have hmul : ∀ a b : Q, @HMul.hMul Q Q Q (@instHMul Q cQ.toMul) a b =
        @HMul.hMul Q Q Q (@instHMul Q Q.toGroup.toMul) a b := by
      rw [hcQ_mul]; intro _ _; rfl
    rw [hmul, hmul]
    exact map_mul (conjAuto Q g) _ _)
  map_smul' c v := by
    simp only [RingHom.id_apply, hsmul]
    let f : Additive Q →+ Additive Q :=
      { toFun := fun w => Additive.ofMul (conjAuto Q g (Additive.toMul w))
        map_zero' := Additive.toMul.injective (by
          simp only [toMul_ofMul, toMul_zero]
          exact map_one (conjAuto Q g))
        map_add' := fun x y => Additive.toMul.injective (by
          simp only [toMul_add, toMul_ofMul]
          exact map_mul (conjAuto Q g) _ _) }
    exact AddMonoidHom.map_nsmul f c.val v

/-- Conjugation action as a `MonoidHom` into `Module.End (ZMod q) (Additive Q)`. -/
def conjLinHom {G : Type*} [Group G] {q : ℕ} (Q : Subgroup G) [cQ : CommGroup Q]
    [Module (ZMod q) (Additive Q)]
    (hsmul : ∀ (c : ZMod q) (v : Additive Q), c • v = c.val • v)
    (hcQ_mul : cQ.toMul = Q.toGroup.toMul) :
    normSub Q →* Module.End (ZMod q) (Additive Q) where
  toFun := conjLin Q hsmul hcQ_mul
  map_one' := LinearMap.ext fun v => by
    change Additive.ofMul (conjAuto Q 1 (Additive.toMul v)) = v
    rw [conjAuto_one]; rfl
  map_mul' g₁ g₂ := LinearMap.ext fun v => by
    change Additive.ofMul (conjAuto Q (g₁ * g₂) (Additive.toMul v)) =
      Additive.ofMul (conjAuto Q g₁ (conjAuto Q g₂ (Additive.toMul v)))
    rw [conjAuto_mul]

lemma conjLinHom_eq_one_iff {G : Type*} [Group G] {q : ℕ} (Q : Subgroup G) [cQ : CommGroup Q]
    [Module (ZMod q) (Additive Q)]
    (hsmul : ∀ (c : ZMod q) (v : Additive Q), c • v = c.val • v)
    (hcQ_mul : cQ.toMul = Q.toGroup.toMul) (g : normSub Q) :
    conjLinHom Q hsmul hcQ_mul g = 1 ↔ g.1 ∈ Subgroup.centralizer (Q : Set G) := by
  constructor
  · intro h x hx
    have hv := congrArg (fun f : Module.End (ZMod q) (Additive Q) =>
      (Additive.toMul (f (Additive.ofMul ⟨x, hx⟩))).1) h
    change g.1 * x * g.1⁻¹ = x at hv
    calc x * g.1 = (g.1 * x * g.1⁻¹) * g.1 := by rw [hv]
      _ = g.1 * x := inv_mul_cancel_right (g.1 * x) g.1
  · intro h
    refine LinearMap.ext fun v => Additive.toMul.injective (Subtype.ext ?_)
    change g.1 * (Additive.toMul v).1 * g.1⁻¹ = (Additive.toMul v).1
    have hc := h (Additive.toMul v).1 (Additive.toMul v).2
    calc g.1 * (Additive.toMul v).1 * g.1⁻¹ = (Additive.toMul v).1 * g.1 * g.1⁻¹ := by rw [← hc]
      _ = (Additive.toMul v).1 := mul_inv_cancel_right _ _

/-- Coprime action decomposition (Fitting / Maschke averaging) on an elementary abelian `q`-subgroup:
if `A ≤ normSub Q` has order coprime to `q`, then `Q = C_Q(A) ⊔ ⁅Q, A⁆` and `C_Q(A) ⊓ ⁅Q, A⁆ = ⊥`. -/
lemma coprime_action_decomp {G : Type*} [Group G] [Finite G] {q : ℕ}
    {Q A : Subgroup G} (hQ : IsElemAbelian q Q)
    (hAnorm : A ≤ normSub Q) (hcop : Nat.Coprime (Nat.card A) q) :
    (Q ⊓ Subgroup.centralizer (A : Set G)) ⊔ ⁅Q, A⁆ = Q ∧
    (Q ⊓ Subgroup.centralizer (A : Set G)) ⊓ ⁅Q, A⁆ = ⊥ := by
  let _ : Fact q.Prime := ⟨hQ.1⟩
  let _ : CommGroup Q := hQ.toCommGroup
  have hpow_add : ∀ v : Additive Q, q • v = 0 := by
    intro v
    apply Additive.toMul.injective
    apply Subtype.ext
    change (Additive.toMul v).1 ^ q = 1
    exact hQ.2.2.1 (Additive.toMul v).1 (Additive.toMul v).2
  let _ : Module (ZMod q) (Additive Q) := zmodModuleOfPow hQ.1 hpow_add
  have hsmul : ∀ (c : ZMod q) (v : Additive Q), c • v = c.val • v := fun _ _ => rfl
  let _ : Fintype A := Fintype.ofFinite A
  have hAcard_ne : (Fintype.card A : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, ← Nat.card_eq_fintype_card]
    intro hdvd
    exact hQ.1.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd dvd_rfl)
  let invA : ZMod q := (Fintype.card A : ZMod q)⁻¹
  have hinvA : invA * (Fintype.card A : ZMod q) = 1 := inv_mul_cancel₀ hAcard_ne
  let act : A →* Module.End (ZMod q) (Additive Q) :=
    (conjLinHom Q hsmul rfl).comp (Subgroup.inclusion hAnorm)
  -- Averaging projection π(v) = |A|⁻¹ • ∑ a : A, act a v
  let π : Module.End (ZMod q) (Additive Q) :=
    invA • ∑ a : A, act a
  have hπ_apply : ∀ v : Additive Q, π v = invA • ∑ a : A, act a v := by
    intro v
    simp only [π, LinearMap.smul_apply, LinearMap.sum_apply]
  have hπ_left : ∀ (a₀ : A) (v : Additive Q), act a₀ (π v) = π v := by
    intro a₀ v
    rw [hπ_apply, map_smul, map_sum]
    congr 1
    have hstep : ∀ a : A, act a₀ (act a v) = act (a₀ * a) v := by
      intro a; rw [map_mul]; rfl
    simp_rw [hstep]
    exact Fintype.sum_equiv (Equiv.mulLeft a₀) _ _ (fun _ => rfl)
  have hπ_right : ∀ (a₀ : A) (v : Additive Q), π (act a₀ v) = π v := by
    intro a₀ v
    rw [hπ_apply, hπ_apply]
    congr 1
    have hstep : ∀ a : A, act a (act a₀ v) = act (a * a₀) v := by
      intro a; rw [map_mul]; rfl
    simp_rw [hstep]
    exact Fintype.sum_equiv (Equiv.mulRight a₀) _ _ (fun _ => rfl)
  have hπ_mem_C : ∀ v : Additive Q, (Additive.toMul (π v)).1 ∈ Q ⊓ Subgroup.centralizer (A : Set G) := by
    intro v
    refine ⟨(Additive.toMul (π v)).2, ?_⟩
    intro a ha
    have hfix := congrArg (fun w : Additive Q => (Additive.toMul w).1) (hπ_left ⟨a, ha⟩ v)
    change a * (Additive.toMul (π v)).1 * a⁻¹ = (Additive.toMul (π v)).1 at hfix
    calc a * (Additive.toMul (π v)).1 = (a * (Additive.toMul (π v)).1 * a⁻¹) * a := by group
      _ = (Additive.toMul (π v)).1 * a := by rw [hfix]
  have hπ_fix_C : ∀ v : Additive Q,
      (Additive.toMul v).1 ∈ Subgroup.centralizer (A : Set G) → π v = v := by
    intro v hv
    rw [hπ_apply]
    have hterm : ∀ a : A, act a v = v := by
      intro a
      apply Additive.toMul.injective
      apply Subtype.ext
      change a.1 * (Additive.toMul v).1 * a.1⁻¹ = (Additive.toMul v).1
      have hc := hv a.1 a.2
      calc a.1 * (Additive.toMul v).1 * a.1⁻¹ = (Additive.toMul v).1 * a.1 * a.1⁻¹ := by rw [hc]
        _ = (Additive.toMul v).1 := mul_inv_cancel_right _ _
    simp_rw [hterm, Finset.sum_const, Finset.card_univ]
    have hns : Fintype.card A • v = (Fintype.card A : ZMod q) • v := by
      symm; rw [hsmul, ZMod.val_natCast, nsmul_mod_eq hpow_add]
    change invA • (Fintype.card A • v) = v
    rw [hns, ← mul_smul, hinvA, one_smul]
  have hcomm_le_Q : ⁅Q, A⁆ ≤ Q := by
    rw [Subgroup.commutator_le]
    intro x hx a ha
    have hax : a * x⁻¹ * a⁻¹ ∈ Q :=
      (Subgroup.mem_normalizer_iff.mp (hAnorm ha) x⁻¹).mp (Q.inv_mem hx)
    have : ⁅x, a⁆ = x * (a * x⁻¹ * a⁻¹) := by simp [commutatorElement_def, mul_assoc]
    rw [this]
    exact Q.mul_mem hx hax
  -- Submodule corresponding to ⁅Q, A⁆ inside Additive Q
  let Bsub : Submodule (ZMod q) (Additive Q) :=
    { carrier := {v : Additive Q | (Additive.toMul v).1 ∈ ⁅Q, A⁆}
      add_mem' := fun {x y} hx hy => by change (Additive.toMul (x + y)).1 ∈ ⁅Q, A⁆; rw [toMul_add]; exact Subgroup.mul_mem _ hx hy
      zero_mem' := by change (1 : G) ∈ ⁅Q, A⁆; exact Subgroup.one_mem _
      smul_mem' := fun c {v} hv => by
        change (Additive.toMul (c • v)).1 ∈ ⁅Q, A⁆
        rw [hsmul]
        change ((Additive.toMul v).1) ^ c.val ∈ ⁅Q, A⁆
        exact Subgroup.pow_mem _ hv c.val }
  have hsub_mem_B : ∀ v : Additive Q, (Additive.toMul (v - π v)).1 ∈ ⁅Q, A⁆ := by
    intro v
    have hv_eq : v - π v = invA • ∑ a : A, (v - act a v) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, smul_sub, ← hπ_apply]
      have hns : Fintype.card A • v = (Fintype.card A : ZMod q) • v := by
        symm; rw [hsmul, ZMod.val_natCast, nsmul_mod_eq hpow_add]
      rw [hns, ← mul_smul, hinvA, one_smul]
    change v - π v ∈ Bsub
    rw [hv_eq]
    apply Bsub.smul_mem
    apply Bsub.sum_mem
    intro a _
    change (Additive.toMul (v - act a v)).1 ∈ ⁅Q, A⁆
    have hval : (Additive.toMul (v - act a v)).1 = ⁅(Additive.toMul v).1, a.1⁆ := by
      rw [toMul_sub, div_eq_mul_inv]
      change (Additive.toMul v).1 * (a.1 * (Additive.toMul v).1 * a.1⁻¹)⁻¹ = _
      simp [commutatorElement_def, mul_assoc]
    rw [hval]
    exact Subgroup.commutator_mem_commutator (Additive.toMul v).2 a.2
  have hB_ker : ∀ x (hx : x ∈ ⁅Q, A⁆), π (Additive.ofMul ⟨x, hcomm_le_Q hx⟩) = 0 := by
    let K : Subgroup G :=
      { carrier := {x : G | ∃ hx : x ∈ Q, π (Additive.ofMul ⟨x, hx⟩) = 0}
        mul_mem' := fun {x y} ⟨hx, hπx⟩ ⟨hy, hπy⟩ => by
          refine ⟨Q.mul_mem hx hy, ?_⟩
          have hadd : Additive.ofMul (⟨x * y, Q.mul_mem hx hy⟩ : Q) =
              Additive.ofMul ⟨x, hx⟩ + Additive.ofMul ⟨y, hy⟩ := rfl
          rw [hadd, map_add, hπx, hπy, add_zero]
        one_mem' := ⟨Q.one_mem, map_zero π⟩
        inv_mem' := fun {x} ⟨hx, hπx⟩ => by
          refine ⟨Q.inv_mem hx, ?_⟩
          have hneg : Additive.ofMul (⟨x⁻¹, Q.inv_mem hx⟩ : Q) =
              -(Additive.ofMul ⟨x, hx⟩) := rfl
          rw [hneg, map_neg, hπx, neg_zero] }
    have hle : ⁅Q, A⁆ ≤ K := by
      rw [Subgroup.commutator_le]
      intro x hx a ha
      have hxQ : ⁅x, a⁆ ∈ Q := hcomm_le_Q (Subgroup.commutator_mem_commutator hx ha)
      refine ⟨hxQ, ?_⟩
      let v : Additive Q := Additive.ofMul ⟨x, hx⟩
      have heq : Additive.ofMul (⟨⁅x, a⁆, hxQ⟩ : Q) = v - act ⟨a, ha⟩ v := by
        apply Additive.toMul.injective
        apply Subtype.ext
        rw [toMul_ofMul, toMul_sub, div_eq_mul_inv]
        change ⁅x, a⁆ = x * (a * x * a⁻¹)⁻¹
        simp [commutatorElement_def, mul_assoc]
      rw [heq, map_sub, hπ_right ⟨a, ha⟩ v, sub_self]
    intro x hx
    exact (hle hx).2
  constructor
  · apply le_antisymm
    · exact sup_le inf_le_left hcomm_le_Q
    · intro x hx
      let v : Additive Q := Additive.ofMul ⟨x, hx⟩
      have hdecomp : v = π v + (v - π v) := by abel
      have hx_eq : x = (Additive.toMul (π v)).1 * (Additive.toMul (v - π v)).1 := by
        have := congrArg (fun w : Additive Q => (Additive.toMul w).1) hdecomp
        exact this
      rw [hx_eq]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left (hπ_mem_C v))
        (Subgroup.mem_sup_right (hsub_mem_B v))
  · rw [eq_bot_iff]
    intro x ⟨⟨hxQ, hxC⟩, hxB⟩
    have h1 := hπ_fix_C (Additive.ofMul ⟨x, hxQ⟩) hxC
    have h2 := hB_ker x hxB
    have h3 : Additive.ofMul (⟨x, hxQ⟩ : Q) = 0 := h1.symm.trans h2
    have h4 : (⟨x, hxQ⟩ : Q) = 1 := Additive.ofMul.injective h3
    exact congrArg Subtype.val h4

lemma coprime_action_sub_commutator_eq_self {G : Type*} [Group G] [Finite G] {q : ℕ}
    {Q A Q₃ : Subgroup G} (hQ : IsElemAbelian q Q)
    (hAnorm : A ≤ normSub Q) (hcop : Nat.Coprime (Nat.card A) q)
    (hQ3_le : Q₃ ≤ ⁅Q, A⁆) (hQ3_ne : Q₃ ≠ ⊥) (hAnorm3 : A ≤ normSub Q₃) :
    Q₃ ⊓ Subgroup.centralizer (A : Set G) = ⊥ ∧ ⁅Q₃, A⁆ = Q₃ := by
  have hQ3_le_Q : Q₃ ≤ Q := hQ3_le.trans (by
    rw [Subgroup.commutator_le]
    intro x hx a ha
    have hax : a * x⁻¹ * a⁻¹ ∈ Q :=
      (Subgroup.mem_normalizer_iff.mp (hAnorm ha) x⁻¹).mp (Q.inv_mem hx)
    have : ⁅x, a⁆ = x * (a * x⁻¹ * a⁻¹) := by simp [commutatorElement_def, mul_assoc]
    rw [this]; exact Q.mul_mem hx hax)
  have hQ3_el : IsElemAbelian q Q₃ :=
    ⟨hQ.1, fun x hx y hy => hQ.2.1 x (hQ3_le_Q hx) y (hQ3_le_Q hy),
      fun x hx => hQ.2.2.1 x (hQ3_le_Q hx), hQ3_ne⟩
  have hinfQ := (coprime_action_decomp hQ hAnorm hcop).2
  have hC3 : Q₃ ⊓ Subgroup.centralizer (A : Set G) = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hx3, hxC⟩
    have : x ∈ (Q ⊓ Subgroup.centralizer (A : Set G)) ⊓ ⁅Q, A⁆ :=
      ⟨⟨hQ3_le_Q hx3, hxC⟩, hQ3_le hx3⟩
    rwa [hinfQ] at this
  have hdecomp3 := (coprime_action_decomp hQ3_el hAnorm3 hcop).1
  rw [hC3, bot_sup_eq] at hdecomp3
  exact ⟨hC3, hdecomp3⟩

/-- Any finite list of pairwise commuting endomorphisms on a nonzero invariant subspace over an
algebraically closed field has a common nonzero eigenvector. -/
lemma exists_common_eigenvector {E V : Type*} [Field E] [IsAlgClosed E]
    [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    (L : List (Module.End E V))
    (hcomm : ∀ f ∈ L, ∀ g ∈ L, f * g = g * f)
    (W : Submodule E V) (hWne : W ≠ ⊥)
    (hinv : ∀ f ∈ L, ∀ w ∈ W, f w ∈ W) :
    ∃ v ∈ W, v ≠ 0 ∧ ∀ f ∈ L, ∃ μ : E, f v = μ • v := by
  induction L generalizing W with
  | nil =>
    obtain ⟨v, hvW, hv0⟩ : ∃ v ∈ W, v ≠ 0 := by
      by_contra h
      apply hWne
      rw [eq_bot_iff]
      intro x hx
      by_contra hx0
      exact h ⟨x, hx, hx0⟩
    exact ⟨v, hvW, hv0, fun _ hf => by simp at hf⟩
  | cons f fs ih =>
    have hf_inv : ∀ w ∈ W, f w ∈ W := hinv f List.mem_cons_self
    let fW : Module.End E W := f.restrict hf_inv
    have hW_nontriv : Nontrivial W := by
      by_contra h
      rw [not_nontrivial_iff_subsingleton] at h
      apply hWne
      rw [eq_bot_iff]
      intro x hx
      have : (⟨x, hx⟩ : W) = 0 := Subsingleton.elim _ _
      exact congrArg Subtype.val this
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue fW
    let W' : Submodule E V := (fW.eigenspace μ).map W.subtype
    have hW'_le : W' ≤ W := by
      rintro _ ⟨w, _, rfl⟩; exact w.2
    have hW'_ne : W' ≠ ⊥ := by
      intro hbot
      apply hμ
      rw [eq_bot_iff]
      intro w hw
      have hmem : (w : V) ∈ W' := ⟨w, hw, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      exact Subtype.ext hmem
    have hW'_eig : ∀ v ∈ W', f v = μ • v := by
      rintro _ ⟨w, hw, rfl⟩
      have h1 := Module.End.mem_eigenspace_iff.mp hw
      exact congrArg Subtype.val h1
    have hW'_inv : ∀ g ∈ fs, ∀ v ∈ W', g v ∈ W' := by
      intro g hg v hv
      have hvW : v ∈ W := hW'_le hv
      have hgvW : g v ∈ W := hinv g (List.mem_cons_of_mem f hg) v hvW
      refine ⟨⟨g v, hgvW⟩, ?_, rfl⟩
      change ⟨g v, hgvW⟩ ∈ fW.eigenspace μ
      rw [Module.End.mem_eigenspace_iff]
      apply Subtype.ext
      change f (g v) = μ • g v
      have hfg : f (g v) = g (f v) := by
        have hc := hcomm f List.mem_cons_self g (List.mem_cons_of_mem f hg)
        exact congrArg (fun h : Module.End E V => h v) hc
      rw [hfg, hW'_eig v hv, map_smul]
    obtain ⟨v, hvW', hv0, hveig⟩ := ih
      (fun a ha b hb => hcomm a (List.mem_cons_of_mem f ha) b (List.mem_cons_of_mem f hb))
      W' hW'_ne hW'_inv
    refine ⟨v, hW'_le hvW', hv0, fun g hg => ?_⟩
    rcases List.mem_cons.mp hg with rfl | hgfs
    · exact ⟨μ, hW'_eig v hvW'⟩
    · exact hveig g hgfs

/-- Simultaneous nonzero eigenvectors for pairwise distinct characters are linearly independent. -/
lemma linearIndependent_common_eigenvectors {E V ι α : Type*} [Field E]
    [AddCommGroup V] [Module E V] [Fintype ι]
    (T : α → Module.End E V) (v : ι → V) (hv : ∀ i, v i ≠ 0)
    (χ : ι → α → E) (heig : ∀ i u, T u (v i) = χ i u • v i)
    (hdist : ∀ i j, i ≠ j → ∃ u, χ i u ≠ χ j u) :
    LinearIndependent E v := by
  rw [Fintype.linearIndependent_iff]
  have hstrong : ∀ (n : ℕ) (c : ι → E),
      (Finset.univ.filter (fun i => c i ≠ 0)).card = n →
      ∑ i, c i • v i = 0 → ∀ i, c i = 0 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro c hcard hsum
      let S := Finset.univ.filter (fun i => c i ≠ 0)
      by_cases hS0 : S.card = 0
      · intro i
        by_contra hci
        have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩
        exact Finset.card_ne_zero.mpr ⟨i, hiS⟩ hS0
      · by_cases hS1 : S.card = 1
        · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hS1
          have haS : a ∈ S := ha ▸ Finset.mem_singleton_self a
          have hca : c a ≠ 0 := (Finset.mem_filter.mp haS).2
          have hsum_a : ∑ i, c i • v i = c a • v a := by
            apply Finset.sum_eq_single a
            · intro b _ hba
              have hcb : c b = 0 := by
                by_contra hcb0
                have hbS : b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hcb0⟩
                rw [ha, Finset.mem_singleton] at hbS
                exact hba hbS
              rw [hcb, zero_smul]
            · intro ha'; exact absurd (Finset.mem_univ a) ha'
          rw [hsum_a] at hsum
          rcases smul_eq_zero.mp hsum with h0 | h0
          · exact absurd h0 hca
          · exact absurd h0 (hv a)
        · have hS2 : 1 < S.card := by omega
          obtain ⟨a, haS, b, hbS, hab⟩ := Finset.one_lt_card.mp hS2
          obtain ⟨u, hu⟩ := hdist a b hab
          let c' : ι → E := fun i => c i * (χ i u - χ b u)
          have hsum' : ∑ i, c' i • v i = 0 := by
            have h1 : T u (∑ i, c i • v i) - χ b u • ∑ i, c i • v i = 0 := by
              rw [hsum, map_zero, smul_zero, sub_self]
            rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib] at h1
            convert h1 using 2 with i
            rw [map_smul, heig i u, smul_smul, smul_smul]
            simp only [c', mul_sub, sub_smul, mul_comm (χ b u) (c i)]
          let S' := Finset.univ.filter (fun i => c' i ≠ 0)
          have hS'sub : S' ⊂ S := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨?_, ?_⟩
            · intro i hi
              have hci' := (Finset.mem_filter.mp hi).2
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
              intro hci0; exact hci' (by simp [c', hci0])
            · intro heq
              have hbS' : b ∈ S' := heq.symm ▸ hbS
              exact (Finset.mem_filter.mp hbS').2 (by simp [c'])
          have hlt : S'.card < n := hcard ▸ Finset.card_lt_card hS'sub
          have hc'0 := ih S'.card hlt c' rfl hsum'
          have hca' : c' a ≠ 0 := mul_ne_zero (Finset.mem_filter.mp haS).2 (sub_ne_zero.mpr hu)
          exact absurd (hc'0 a) hca'
  intro c hsum
  exact hstrong _ c rfl hsum

/-- Frobenius Rank Lemma (Lemma 7 of Jabara-Keller / Keller 1995):
in a `σ`-reduced group whose primes are all `≥ p_min`, every Sylow `p`-subgroup in layer `k ≥ 2`
satisfies `p ^ p_min ≤ |P|`. -/
lemma SRData.srData_layer_card_ge_pow {G : Type} [Group G] [Finite G] (d : SRData G)
    {p_min : ℕ} (hmin : ∀ r ∈ d.primes, p_min ≤ r)
    {k p : ℕ} (hk : 2 ≤ k) (hp : p ∈ d.layerPrimes k) :
    p ^ p_min ≤ Nat.card (d.sylow p) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  -- Layer k'+1 faithful on P, and layer k' faithful on R
  obtain ⟨ir, ip, hir, hip, hir_lt_ip, hip_eq, hr_layer, hr_faith⟩ :=
    d.exists_faithful_prev_layer hp
  set r := d.primes[ir] with hr_def
  obtain ⟨iq, ir', hiq, hir', hiq_lt_ir', hir'_eq, hq_layer, hq_faith⟩ :=
    d.exists_faithful_prev_layer hr_layer
  set q := d.primes[iq] with hq_def
  have hir'_eq_ir : ir' = ir := (d.nodup.getElem_inj_iff).mp hir'_eq
  have hiq_lt_ir : iq < ir := hir'_eq_ir ▸ hiq_lt_ir'
  have hiq_lt_ip : iq < ip := hiq_lt_ir.trans hir_lt_ip
  have hp_mem : p ∈ d.primes := (d.mem_layerPrimes_iff _ _).mp hp |>.1
  have hr_mem : r ∈ d.primes := List.getElem_mem hir
  have hq_mem : q ∈ d.primes := List.getElem_mem hiq
  have hp_prime : p.Prime := (d.elem p hp_mem).1
  have hr_prime : r.Prime := (d.elem r hr_mem).1
  have hq_prime : q.Prime := (d.elem q hq_mem).1
  have hqr_ne : q ≠ r := fun h => absurd ((d.nodup.getElem_inj_iff).mp h) (by omega)
  have hrp_ne : r ≠ p := fun h => absurd ((d.nodup.getElem_inj_iff).mp (h.trans hip_eq.symm)) (by omega)
  have hpmin_le_q : p_min ≤ q := hmin q hq_mem
  -- Normalizations: Q normalizes R and P; R normalizes P
  have hQ_norm_R : d.sylow q ≤ normSub (d.sylow r) := d.normalizes hiq hir hiq_lt_ir
  have hQ_norm_P : d.sylow q ≤ normSub (d.sylow p) := by
    rw [← hip_eq]; exact d.normalizes hiq hip hiq_lt_ip
  have hR_norm_P : d.sylow r ≤ normSub (d.sylow p) := by
    rw [← hip_eq]; exact d.normalizes hir hip hir_lt_ip
  -- Pick y ∈ d.sylow q of order q, let Y = zpowers y
  obtain ⟨eq_card, heq_pos, hQcard⟩ := (d.elem q hq_mem).card_eq_pow
  have hq_dvd_Q : q ∣ Nat.card (d.sylow q) := by rw [hQcard]; exact dvd_pow_self q (by omega)
  obtain ⟨⟨y, hyQ⟩, hyord_sub⟩ := exists_elem_order_prime (G := d.sylow q) hq_prime hq_dvd_Q
  have hyord : orderOf y = q := (Subgroup.orderOf_coe (⟨y, hyQ⟩ : d.sylow q)).trans hyord_sub
  let Y : Subgroup G := Subgroup.zpowers y
  have hY_le_Q : Y ≤ d.sylow q := Subgroup.zpowers_le.mpr hyQ
  have hY_card : Nat.card Y = q := by rw [Nat.card_zpowers, hyord]
  have hY_cop_r : Nat.Coprime (Nat.card Y) r := by
    rw [hY_card]; exact (Nat.coprime_primes hq_prime hr_prime).mpr hqr_ne
  -- R₁ := ⁅d.sylow r, Y⁆ is nontrivial, Y-invariant, and satisfies ⁅R₁, Y⁆ = R₁
  let R₁ : Subgroup G := ⁅d.sylow r, Y⁆
  have hY_norm_R : Y ≤ normSub (d.sylow r) := hY_le_Q.trans hQ_norm_R
  have hR1_le_R : R₁ ≤ d.sylow r := by
    rw [Subgroup.commutator_le]
    intro x hx z hz
    have hzx : z * x⁻¹ * z⁻¹ ∈ d.sylow r :=
      (Subgroup.mem_normalizer_iff.mp (hY_norm_R hz) x⁻¹).mp ((d.sylow r).inv_mem hx)
    have : ⁅x, z⁆ = x * (z * x⁻¹ * z⁻¹) := by simp [commutatorElement_def, mul_assoc]
    rw [this]; exact (d.sylow r).mul_mem hx hzx
  have hR1_ne : R₁ ≠ ⊥ := by
    intro hbot
    have hyC : y ∈ Subgroup.centralizer (d.sylow r : Set G) := by
      intro x hx
      have h1 : ⁅x, y⁆ ∈ R₁ := Subgroup.commutator_mem_commutator hx (Subgroup.mem_zpowers y)
      rw [hbot, Subgroup.mem_bot] at h1
      exact commutatorElement_eq_one_iff_mul_comm.mp h1
    have hy_bot : y ∈ d.sylow q ⊓ Subgroup.centralizer (d.sylow r : Set G) := ⟨hyQ, hyC⟩
    rw [hq_faith, Subgroup.mem_bot] at hy_bot
    rw [hy_bot, orderOf_one] at hyord
    exact hq_prime.ne_one hyord.symm
  have hY_norm_R1 : Y ≤ normSub R₁ := by
    intro z hz
    rw [Subgroup.mem_normalizer_iff]
    have hconj_le : ∀ w ∈ Y, R₁ ≤ R₁.comap (MulAut.conj w).toMonoidHom := by
      intro w hw
      rw [Subgroup.commutator_le]
      intro x hx u hu
      show w * ⁅x, u⁆ * w⁻¹ ∈ R₁
      have h1 : w * ⁅x, u⁆ * w⁻¹ = ⁅w * x * w⁻¹, w * u * w⁻¹⁆ := by
        simp [commutatorElement_def]; group
      rw [h1]
      exact Subgroup.commutator_mem_commutator
        ((Subgroup.mem_normalizer_iff.mp (hY_norm_R hw) x).mp hx)
        (Y.mul_mem (Y.mul_mem hw hu) (Y.inv_mem hw))
    intro x
    constructor
    · intro hx; exact hconj_le z hz hx
    · intro hzx
      have := hconj_le z⁻¹ (Y.inv_mem hz) hzx
      simpa [MulAut.conj_apply, mul_assoc] using this
  have hR1_comm_Y : ⁅R₁, Y⁆ = R₁ :=
    (coprime_action_sub_commutator_eq_self (d.elem r hr_mem) hY_norm_R hY_cop_r le_rfl hR1_ne
      hY_norm_R1).2
  -- Pick nontrivial r₀ ∈ R₁; since R acts faithfully on P, r₀ ∉ centralizer P
  obtain ⟨r₀, hr₀_mem, hr₀_ne⟩ : ∃ x ∈ R₁, x ≠ 1 := by
    by_contra h
    apply hR1_ne
    rw [eq_bot_iff]
    intro x hx
    by_contra hx1
    exact h ⟨x, hx, hx1⟩
  have hr₀_not_cent : r₀ ∉ Subgroup.centralizer (d.sylow p : Set G) := by
    intro hc
    have : r₀ ∈ d.sylow r ⊓ Subgroup.centralizer (d.sylow p : Set G) := ⟨hR1_le_R hr₀_mem, hc⟩
    rw [hr_faith, Subgroup.mem_bot] at this
    exact hr₀_ne this
  -- Build ZMod p-module on Additive (d.sylow p), basis of size m = finrank, extend to E = AlgebraicClosure (ZMod p)
  let _ : Fact p.Prime := ⟨hp_prime⟩
  let P := d.sylow p
  let _ : CommGroup P := (d.elem p hp_mem).toCommGroup
  have hP_pow : ∀ v : Additive P, p • v = 0 := by
    intro v
    apply Additive.toMul.injective
    apply Subtype.ext
    change (Additive.toMul v).1 ^ p = 1
    exact (d.elem p hp_mem).2.2.1 (Additive.toMul v).1 (Additive.toMul v).2
  let _ : Module (ZMod p) (Additive P) := zmodModuleOfPow hp_prime hP_pow
  have hsmulP : ∀ (c : ZMod p) (v : Additive P), c • v = c.val • v := fun _ _ => rfl
  let _ : Fintype P := Fintype.ofFinite P
  let _ : Fintype (Additive P) := Fintype.ofFinite (Additive P)
  let m := Module.finrank (ZMod p) (Additive P)
  have hP_card_eq : Nat.card P = p ^ m := by
    rw [Nat.card_eq_fintype_card]
    have h1 : Fintype.card (Additive P) = (Fintype.card (ZMod p)) ^ m :=
      Module.card_eq_pow_finrank (K := ZMod p) (V := Additive P)
    rw [ZMod.card p] at h1
    simpa [Fintype.card_congr Additive.toMul] using h1
  -- Extend conjugation matrices to E := AlgebraicClosure (ZMod p) acting on V := Fin m → E
  let E := AlgebraicClosure (ZMod p)
  let b : Module.Basis (Fin m) (ZMod p) (Additive P) := Module.finBasis (ZMod p) (Additive P)
  let φ_ext : Module.End (ZMod p) (Additive P) →+* Module.End E (Fin m → E) :=
    ((Matrix.toLinAlgEquiv' (R := E) (n := Fin m)).toRingHom).comp
      ((RingHom.mapMatrix (algebraMap (ZMod p) E)).comp
        (LinearMap.toMatrixAlgEquiv b).toRingHom)
  have hφ_inj : Function.Injective φ_ext := by
    intro f g hfg
    have h1 : RingHom.mapMatrix (algebraMap (ZMod p) E) (LinearMap.toMatrixAlgEquiv b f) =
        RingHom.mapMatrix (algebraMap (ZMod p) E) (LinearMap.toMatrixAlgEquiv b g) :=
      (Matrix.toLinAlgEquiv' (R := E) (n := Fin m)).injective hfg
    have h2 : LinearMap.toMatrixAlgEquiv b f = LinearMap.toMatrixAlgEquiv b g := by
      ext i j
      exact (algebraMap (ZMod p) E).injective (congrFun (congrFun h1 i) j)
    exact (LinearMap.toMatrixAlgEquiv b).injective h2
  let T : normSub P →* Module.End E (Fin m → E) :=
    φ_ext.toMonoidHom.comp (conjLinHom P hsmulP rfl)
  have hT_eq_one_iff : ∀ g : normSub P, T g = 1 ↔ g.1 ∈ Subgroup.centralizer (P : Set G) := by
    intro g
    constructor
    · intro h
      have h1 : conjLinHom P hsmulP rfl g = 1 := hφ_inj (by simpa [T] using h)
      exact (conjLinHom_eq_one_iff P hsmulP rfl g).mp h1
    · intro h
      have h1 : conjLinHom P hsmulP rfl g = 1 :=
        (conjLinHom_eq_one_iff P hsmulP rfl g).mpr h
      show φ_ext (conjLinHom P hsmulP rfl g) = 1
      rw [h1, map_one]
  -- Let TR : R₁ →* End E V and Ty := T ⟨y, ...⟩
  have hR1_norm_P : R₁ ≤ normSub P := hR1_le_R.trans hR_norm_P
  let TR : R₁ →* Module.End E (Fin m → E) := T.comp (Subgroup.inclusion hR1_norm_P)
  let yN : normSub P := ⟨y, hQ_norm_P hyQ⟩
  let Ty : Module.End E (Fin m → E) := T yN
  -- Step 1: W := range (TR r₀ - 1) is nonzero, R₁-invariant, and TR r₀ has no nonzero fixed vector in W
  let r₀' : R₁ := ⟨r₀, hr₀_mem⟩
  let W : Submodule E (Fin m → E) := LinearMap.range (TR r₀' - 1)
  have hW_ne : W ≠ ⊥ := by
    intro hbot
    have hTr0_eq : TR r₀' = 1 := LinearMap.ext fun v => by
      have hv : (TR r₀' - 1) v ∈ W := LinearMap.mem_range_self _ v
      rw [hbot, Submodule.mem_bot] at hv
      exact sub_eq_zero.mp hv
    exact hr₀_not_cent ((hT_eq_one_iff ⟨r₀, hR1_norm_P hr₀_mem⟩).mp hTr0_eq)
  have hR1_comm : ∀ u₁ u₂ : R₁, TR u₁ * TR u₂ = TR u₂ * TR u₁ := by
    intro u₁ u₂
    rw [← map_mul, ← map_mul]
    congr 1
    apply Subtype.ext
    exact (d.elem r hr_mem).2.1 u₁.1 (hR1_le_R u₁.2) u₂.1 (hR1_le_R u₂.2)
  have hW_inv : ∀ u : R₁, ∀ w ∈ W, TR u w ∈ W := by
    rintro u _ ⟨z, rfl⟩
    refine ⟨TR u z, ?_⟩
    change (TR r₀' - 1) (TR u z) = TR u ((TR r₀' - 1) z)
    simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub]
    have hc := congrArg (fun f : Module.End E (Fin m → E) => f z) (hR1_comm r₀' u)
    simpa [Module.End.mul_apply] using hc
  have hW_no_fix : ∀ w ∈ W, TR r₀' w = w → w = 0 := by
    rintro _ ⟨z, rfl⟩ hfix
    have hpow_r : (TR r₀') ^ r = 1 := by
      rw [← map_pow]
      have hr0_pow : r₀' ^ r = 1 := by
        apply Subtype.ext
        simpa using (d.elem r hr_mem).2.2.1 r₀ (hR1_le_R hr₀_mem)
      rw [hr0_pow, map_one]
    -- S := ∑ i < r, (TR r₀')^i applied to w = (TR r₀' - 1) z is both 0 and r • w
    let S : Module.End E (Fin m → E) := ∑ i ∈ Finset.range r, (TR r₀') ^ i
    have hSw_zero : S ((TR r₀' - 1) z) = 0 := by
      have hmul : S * (TR r₀' - 1) = (TR r₀') ^ r - 1 := by
        simp only [S, Finset.sum_mul, mul_sub, mul_one]
        have hstep : ∀ i : ℕ, (TR r₀') ^ i * TR r₀' = (TR r₀') ^ (i + 1) := fun i => (pow_succ _ i).symm
        simp_rw [hstep]
        simpa [pow_zero] using Finset.sum_range_sub (fun i => (TR r₀') ^ i) r
      have := congrArg (fun f : Module.End E (Fin m → E) => f z) hmul
      change S ((TR r₀' - 1) z) = ((TR r₀') ^ r - 1) z at this
      rw [this, hpow_r, sub_self, LinearMap.zero_apply]
    have hSw_r : S ((TR r₀' - 1) z) = (r : E) • ((TR r₀' - 1) z) := by
      simp only [S, LinearMap.sum_apply]
      have hterm : ∀ i : ℕ, ((TR r₀') ^ i) ((TR r₀' - 1) z) = (TR r₀' - 1) z := by
        intro i
        induction i with
        | zero => rw [pow_zero, Module.End.one_apply]
        | succ i ih =>
          rw [pow_succ', Module.End.mul_apply, ih, hfix]
      simp_rw [hterm, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul E]
    have hr_ne_zero : (r : E) ≠ 0 := by
      have hrZ : (r : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        intro hdvd
        exact hrp_ne ((Nat.prime_dvd_prime_iff_eq hp_prime hr_prime).mp hdvd).symm
      have : (r : E) = algebraMap (ZMod p) E (r : ZMod p) := by simp
      rw [this]
      exact (map_ne_zero (algebraMap (ZMod p) E)).mpr hrZ
    rw [hSw_r] at hSw_zero
    exact (smul_eq_zero.mp hSw_zero).resolve_left hr_ne_zero
  -- Step 2: Find common nonzero eigenvector v ∈ W for all TR u (u : R₁)
  let _ : Fintype R₁ := Fintype.ofFinite R₁
  let L_end : List (Module.End E (Fin m → E)) := (Finset.univ : Finset R₁).toList.map TR
  obtain ⟨v, hvW, hv0, hveig⟩ := exists_common_eigenvector L_end
    (by
      intro f hf g hg
      rcases List.mem_map.mp hf with ⟨u₁, _, rfl⟩
      rcases List.mem_map.mp hg with ⟨u₂, _, rfl⟩
      exact hR1_comm u₁ u₂)
    W hW_ne
    (by
      intro f hf w hw
      rcases List.mem_map.mp hf with ⟨u, _, rfl⟩
      exact hW_inv u w hw)
  have hv_all : ∀ u : R₁, ∃ μ : E, TR u v = μ • v := by
    intro u
    exact hveig (TR u) (List.mem_map.mpr ⟨u, Finset.mem_toList.mpr (Finset.mem_univ u), rfl⟩)
  let χ : R₁ → E := fun u => Classical.choose (hv_all u)
  have hχ_spec : ∀ u : R₁, TR u v = χ u • v := fun u => Classical.choose_spec (hv_all u)
  have hχ_one : χ 1 = 1 := by
    have h := hχ_spec 1
    rw [map_one, Module.End.one_apply] at h
    exact smul_left_injective E hv0 (by simpa using h.symm)
  have hχ_mul : ∀ u₁ u₂ : R₁, χ (u₁ * u₂) = χ u₁ * χ u₂ := by
    intro u₁ u₂
    have h1 := hχ_spec (u₁ * u₂)
    rw [map_mul, Module.End.mul_apply, hχ_spec u₂, map_smul, hχ_spec u₁, smul_smul, mul_comm] at h1
    exact smul_left_injective E hv0 h1.symm
  have hχ_r0_ne : χ r₀' ≠ 1 := by
    intro h1
    have hfix : TR r₀' v = v := by rw [hχ_spec r₀', h1, one_smul]
    exact hv0 (hW_no_fix v hvW hfix)
  -- Step 3: Conjugate v by Ty^a (a : Fin q)
  have hy_conj_R1 : ∀ (a : ℤ) (u : R₁), y ^ a * u.1 * (y ^ a)⁻¹ ∈ R₁ := by
    intro a u
    have hya : y ^ a ∈ Y := Subgroup.mem_zpowers_iff.mpr ⟨a, rfl⟩
    exact (Subgroup.mem_normalizer_iff.mp (hY_norm_R1 hya) u.1).mp u.2
  let conjY : ℤ → R₁ → R₁ := fun a u => ⟨y ^ a * u.1 * (y ^ a)⁻¹, hy_conj_R1 a u⟩
  have hTR_conjY : ∀ (a : ℕ) (u : R₁),
      TR u ((Ty ^ a) v) = χ (conjY (-(a : ℤ)) u) • ((Ty ^ a) v) := by
    intro a u
    have hya_eq : Ty ^ a = T (yN ^ a) := (map_pow T yN a).symm
    have hcomm_op : TR u * (Ty ^ a) = (Ty ^ a) * TR (conjY (-(a : ℤ)) u) := by
      rw [hya_eq]
      change T ⟨u.1, hR1_norm_P u.2⟩ * T (yN ^ a) = T (yN ^ a) * T ⟨(conjY (-(a : ℤ)) u).1, _⟩
      rw [← map_mul, ← map_mul]
      congr 1
      apply Subtype.ext
      simp only [Subgroup.coe_mul, Subgroup.coe_pow, conjY, yN, zpow_neg, zpow_natCast]
      group
    have h1 := congrArg (fun f : Module.End E (Fin m → E) => f v) hcomm_op
    change TR u ((Ty ^ a) v) = (Ty ^ a) (TR (conjY (-(a : ℤ)) u) v) at h1
    rw [h1, hχ_spec, map_smul]
  let vs : Fin q → (Fin m → E) := fun a => (Ty ^ a.1) v
  let χs : Fin q → R₁ → E := fun a u => χ (conjY (-(a.1 : ℤ)) u)
  have hvs_ne : ∀ a : Fin q, vs a ≠ 0 := by
    intro a h0
    have hinv' : T (yN⁻¹ ^ a.1) * Ty ^ a.1 = 1 := by
      rw [← map_pow, ← map_mul, inv_pow, inv_mul_cancel, map_one]
    have hv_eq : v = T (yN⁻¹ ^ a.1) (vs a) := by
      have := congrArg (fun f : Module.End E (Fin m → E) => f v) hinv'
      simpa [vs, Module.End.mul_apply] using this.symm
    rw [h0, map_zero] at hv_eq
    exact hv0 hv_eq
  have hχs_dist : ∀ a b : Fin q, a ≠ b → ∃ u : R₁, χs a u ≠ χs b u := by
    intro a b hab
    by_contra hall
    have hall' : ∀ u : R₁, χs a u = χs b u := fun u => by
      by_contra hne; exact hall ⟨u, hne⟩
    have hshift : ∃ t : ℕ, 0 < t ∧ t < q ∧ ∀ u : R₁, χ (conjY (t : ℤ) u) = χ u := by
      have hdiff : ∀ (i j : Fin q), i.1 < j.1 → (∀ u : R₁, χs i u = χs j u) →
          ∃ t : ℕ, 0 < t ∧ t < q ∧ ∀ u : R₁, χ (conjY (t : ℤ) u) = χ u := by
        intro i j hij heq
        refine ⟨j.1 - i.1, by omega, by omega, fun u => ?_⟩
        have h1 := heq (conjY (j.1 : ℤ) u)
        simp only [χs] at h1
        have h2 : conjY (-(i.1 : ℤ)) (conjY (j.1 : ℤ) u) = conjY ((j.1 - i.1 : ℕ) : ℤ) u := by
          apply Subtype.ext
          simp only [conjY]
          have hpow_add : y ^ (-(i.1 : ℤ)) * y ^ (j.1 : ℤ) = y ^ ((j.1 - i.1 : ℕ) : ℤ) := by
            rw [← zpow_add]; congr 1; omega
          have hpow_inv : (y ^ (j.1 : ℤ))⁻¹ * (y ^ (-(i.1 : ℤ)))⁻¹ = (y ^ ((j.1 - i.1 : ℕ) : ℤ))⁻¹ := by
            rw [← mul_inv_rev, hpow_add]
          calc y ^ (-(i.1 : ℤ)) * (y ^ (j.1 : ℤ) * u.1 * (y ^ (j.1 : ℤ))⁻¹) * (y ^ (-(i.1 : ℤ)))⁻¹
              = (y ^ (-(i.1 : ℤ)) * y ^ (j.1 : ℤ)) * u.1 * ((y ^ (j.1 : ℤ))⁻¹ * (y ^ (-(i.1 : ℤ)))⁻¹) := by group
            _ = y ^ ((j.1 - i.1 : ℕ) : ℤ) * u.1 * (y ^ ((j.1 - i.1 : ℕ) : ℤ))⁻¹ := by rw [hpow_add, hpow_inv]
        have h3 : conjY (-(j.1 : ℤ)) (conjY (j.1 : ℤ) u) = u := by
          apply Subtype.ext
          simp only [conjY, zpow_neg]
          group
        rw [h2, h3] at h1
        exact h1
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
      · exact hdiff a b hlt hall'
      · exact hdiff b a hgt (fun u => (hall' u).symm)
    obtain ⟨t, ht0, htq, hfix_t⟩ := hshift
    obtain ⟨k, hk⟩ : ∃ k : ℕ, (t * k) % q = 1 := by
      let _ : Fact q.Prime := ⟨hq_prime⟩
      have htZ : (t : ZMod q) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt ht0 htq
      refine ⟨((t : ZMod q)⁻¹).val, ?_⟩
      have hmul : ((t * ((t : ZMod q)⁻¹).val : ℕ) : ZMod q) = 1 := by
        push_cast
        rw [ZMod.natCast_zmod_val, mul_inv_cancel₀ htZ]
      have hval := congrArg ZMod.val hmul
      rwa [ZMod.val_natCast, ZMod.val_one] at hval
    have hfix_mul : ∀ (s : ℕ) (u : R₁), χ (conjY ((t * s : ℕ) : ℤ) u) = χ u := by
      intro s
      induction s with
      | zero =>
        intro u
        have : conjY (0 : ℤ) u = u := by apply Subtype.ext; simp [conjY]
        simpa using congrArg χ this
      | succ s ih =>
        intro u
        have heq : conjY ((t * (s + 1) : ℕ) : ℤ) u = conjY (t : ℤ) (conjY ((t * s : ℕ) : ℤ) u) := by
          apply Subtype.ext
          simp only [conjY]
          have h1 : y ^ ((t * (s + 1) : ℕ) : ℤ) = y ^ (t : ℤ) * y ^ ((t * s : ℕ) : ℤ) := by
            rw [← zpow_add]; congr 1; push_cast; ring
          rw [h1, mul_inv_rev]; group
        rw [heq, hfix_t, ih]
    have hytk : y ^ ((t * k : ℕ) : ℤ) = y ^ (1 : ℤ) := by
      rw [zpow_natCast, zpow_one, ← pow_mod_orderOf, hyord, hk, pow_one]
    have hfix_1 : ∀ u : R₁, χ (conjY (1 : ℤ) u) = χ u := by
      intro u
      have : conjY (1 : ℤ) u = conjY ((t * k : ℕ) : ℤ) u := by
        apply Subtype.ext; simp only [conjY, hytk]
      rw [this]; exact hfix_mul k u
    have hfix_z : ∀ (z : ℤ) (u : R₁), χ (conjY z u) = χ u := by
      intro z u
      have hfix_nat : ∀ (n : ℕ) (u : R₁), χ (conjY (n : ℤ) u) = χ u := by
        intro n
        induction n with
        | zero =>
          intro u; have : conjY (0 : ℤ) u = u := by apply Subtype.ext; simp [conjY]
          simpa using congrArg χ this
        | succ n ih =>
          intro u
          have heq : conjY ((n + 1 : ℕ) : ℤ) u = conjY (1 : ℤ) (conjY (n : ℤ) u) := by
            apply Subtype.ext; simp only [conjY]
            have h1 : y ^ ((n + 1 : ℕ) : ℤ) = y ^ (1 : ℤ) * y ^ (n : ℤ) := by
              rw [← zpow_add]; congr 1; omega
            rw [h1, mul_inv_rev]; group
          rw [heq, hfix_1, ih]
      have hz_eq : y ^ z = y ^ (z.emod q).toNat := by
        have hqpos : (0 : ℤ) < q := by exact_mod_cast hq_prime.pos
        have hmod : z = (q : ℤ) * (z / q) + z % q := (Int.mul_ediv_add_emod z q).symm
        have hnonneg : 0 ≤ z % q := Int.emod_nonneg z hqpos.ne'
        conv_lhs => rw [hmod, zpow_add, zpow_mul]
        have hyq : y ^ (q : ℤ) = 1 := by rw [zpow_natCast, ← hyord, pow_orderOf_eq_one]
        rw [hyq, one_zpow, one_mul, ← zpow_natCast]
        congr 1; exact (Int.toNat_of_nonneg hnonneg).symm
      have : conjY z u = conjY ((z.emod q).toNat : ℤ) u := by
        apply Subtype.ext; simp only [conjY, zpow_natCast, hz_eq]
      rw [this]; exact hfix_nat _ u
    let Kχ : Subgroup G :=
      { carrier := {x : G | ∃ hx : x ∈ R₁, χ ⟨x, hx⟩ = 1}
        mul_mem' := fun {x₁ x₂} ⟨h1, hc1⟩ ⟨h2, hc2⟩ =>
          ⟨R₁.mul_mem h1 h2, by
            change χ (⟨x₁, h1⟩ * ⟨x₂, h2⟩) = 1
            rw [hχ_mul, hc1, hc2, mul_one]⟩
        one_mem' := ⟨R₁.one_mem, hχ_one⟩
        inv_mem' := fun {x} ⟨hx, hcx⟩ =>
          ⟨R₁.inv_mem hx, by
            have h1 := hχ_mul ⟨x, hx⟩ ⟨x⁻¹, R₁.inv_mem hx⟩
            have h2 : (⟨x, hx⟩ : R₁) * ⟨x⁻¹, R₁.inv_mem hx⟩ = 1 := by
              apply Subtype.ext; exact mul_inv_cancel x
            rw [h2, hχ_one, hcx, one_mul] at h1
            exact h1.symm⟩ }
    have hR1_le_K : R₁ ≤ Kχ := by
      rw [← hR1_comm_Y, Subgroup.commutator_le]
      intro x hx w hw
      obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw
      have hcomm_mem : ⁅x, y ^ z⁆ ∈ R₁ := by
        rw [← hR1_comm_Y]; exact Subgroup.commutator_mem_commutator hx hw
      refine ⟨hcomm_mem, ?_⟩
      have heq : (⟨⁅x, y ^ z⁆, hcomm_mem⟩ : R₁) = ⟨x, hx⟩ * conjY z ⟨x⁻¹, R₁.inv_mem hx⟩ := by
        apply Subtype.ext; simp [conjY, commutatorElement_def, mul_assoc]
      rw [heq, hχ_mul, hfix_z]
      have h1 := hχ_mul ⟨x, hx⟩ ⟨x⁻¹, R₁.inv_mem hx⟩
      have h2 : (⟨x, hx⟩ : R₁) * ⟨x⁻¹, R₁.inv_mem hx⟩ = 1 := by
        apply Subtype.ext; exact mul_inv_cancel x
      rw [h2, hχ_one] at h1
      exact h1.symm
    exact hχ_r0_ne (hR1_le_K hr₀_mem).2
  -- Step 4: Linear independence of vs : Fin q → (Fin m → E) gives q ≤ m!
  have hli : LinearIndependent E vs :=
    linearIndependent_common_eigenvectors TR vs hvs_ne χs (fun a u => hTR_conjY a.1 u) hχs_dist
  have hq_le_m : q ≤ m := by
    have h1 := hli.fintype_card_le_finrank
    simpa [Module.finrank_fin_fun] using h1
  rw [hP_card_eq]
  exact Nat.pow_le_pow_right hp_prime.pos (hpmin_le_q.trans hq_le_m)


/- Section 4: Central Schur's Lemma, SRData reduction along a normal Sylow subgroup,
and Keller (1995) Lemma 4 -/

/-- Central Schur's Lemma for elementary abelian subgroups:
if `A ≤ normSub Q` acts irreducibly on elementary abelian `Q` and `E₀ ≤ A ⊓ C_G(A)`,
then for any elementary abelian `p`-subgroup `P`, `[E₀ ⊓ P : E₀ ⊓ P ⊓ C_G(Q)] ≤ p`. -/
lemma isCyclic_of_subring_inj_hom {E G : Type*} [Ring E] [Group G] [Finite G]
    (R : Subring E)
    (hcomm : ∀ a ∈ R, ∀ b ∈ R, a * b = b * a)
    (h10 : (1 : E) ≠ 0)
    (hnzd : ∀ a ∈ R, ∀ b ∈ R, a * b = 0 → a = 0 ∨ b = 0)
    (f : G →* E) (hfR : ∀ x, f x ∈ R) (hf : Function.Injective f) : IsCyclic G := by
  let cR : CommRing R :=
    { (R.toRing : Ring R) with mul_comm := fun a b => Subtype.ext (hcomm a.1 a.2 b.1 b.2) }
  have hnt : Nontrivial R :=
    ⟨⟨⟨1, R.one_mem⟩, ⟨0, R.zero_mem⟩, fun h => h10 (congrArg Subtype.val h)⟩⟩
  have hnzd' : @NoZeroDivisors R cR.toRing.toMul cR.toRing.toZero :=
    ⟨fun {a b} h => (hnzd a.1 a.2 b.1 b.2 (congrArg Subtype.val h)).imp Subtype.ext Subtype.ext⟩
  let dR : @IsDomain R cR.toSemiring := @NoZeroDivisors.to_isDomain R cR.toRing hnt hnzd'
  let f' : @MonoidHom G R _ cR.toMonoid.toMulOneClass.toMulOne :=
    { toFun := fun x => ⟨f x, hfR x⟩
      map_one' := Subtype.ext (map_one f)
      map_mul' := fun x y => Subtype.ext (map_mul f x y) }
  exact @isCyclic_of_injective_ringHom R G cR dR _ _ f' (fun x y h => hf (congrArg Subtype.val h))

lemma elemAbelian_index_le_prime_of_subring {G E : Type*} [Group G] [Finite G] [Ring E]
    (R : Subring E)
    (hcomm : ∀ f ∈ R, ∀ g ∈ R, f * g = g * f)
    (h10 : (1 : E) ≠ 0)
    (hnzd : ∀ f ∈ R, ∀ g ∈ R, f * g = 0 → f = 0 ∨ g = 0)
    {p : ℕ} {F K : Subgroup G} (hp : p.Prime)
    (hFp : ∀ x ∈ F, x ^ p = 1) (hKF : K ≤ F)
    (ψ : F →* E) (hψR : ∀ x : F, ψ x ∈ R)
    (hker : ψ.ker = K.subgroupOf F) :
    Nat.card F ≤ Nat.card K * p := by
  let ψlift : F ⧸ ψ.ker →* E := QuotientGroup.lift ψ.ker ψ (fun _ hx => hx)
  have hlift_inj : Function.Injective ψlift := by
    intro a b hab
    refine QuotientGroup.induction_on a (fun x => QuotientGroup.induction_on b (fun y hxy => ?_)) hab
    change ψ x = ψ y at hxy
    rw [QuotientGroup.eq]
    change ψ (x⁻¹ * y) = 1
    rw [map_mul, ← hxy, ← map_mul, inv_mul_cancel, map_one]
  have hcyc : IsCyclic (F ⧸ ψ.ker) :=
    isCyclic_of_subring_inj_hom R hcomm h10 hnzd ψlift
      (fun x => QuotientGroup.induction_on x hψR) hlift_inj
  obtain ⟨g, hg⟩ := hcyc.exists_generator
  have hgp : g ^ p = 1 := by
    refine QuotientGroup.induction_on g (fun x => ?_)
    change (QuotientGroup.mk' ψ.ker x) ^ p = 1
    rw [← map_pow]
    have hxp : x ^ p = 1 := Subtype.ext (by simpa using hFp x.1 x.2)
    rw [hxp, map_one]
  have hord_le : orderOf g ≤ p := Nat.le_of_dvd hp.pos (orderOf_dvd_of_pow_eq_one hgp)
  have hquot_card : Nat.card (F ⧸ ψ.ker) ≤ p := by
    have htop : Subgroup.zpowers g = ⊤ := eq_top_iff.mpr (fun y _ => hg y)
    have h1 : Nat.card (F ⧸ ψ.ker) = orderOf g := by
      rw [← Nat.card_zpowers g, htop, Subgroup.card_top]
    omega
  have hker_card : Nat.card ψ.ker = Nat.card K := by
    rw [hker]
    have heq : (K.subgroupOf F).map F.subtype = K := Subgroup.map_subgroupOf_eq_of_le hKF
    conv_rhs => rw [← heq]
    exact Nat.card_congr ((K.subgroupOf F).equivMapOfInjective F.subtype Subtype.val_injective).toEquiv
  have hmul : Nat.card F = Nat.card ψ.ker * Nat.card (F ⧸ ψ.ker) := by
    have h1 := Subgroup.card_mul_index ψ.ker
    rw [Subgroup.index_eq_card] at h1
    exact h1.symm
  rw [hmul, hker_card]
  exact Nat.mul_le_mul_left (Nat.card K) hquot_card

lemma central_elemAbelian_index_le_prime {G : Type*} [Group G] [Finite G]
    {p q : ℕ} {P Q A E₀ : Subgroup G}
    (hP : IsElemAbelian p P) (hQ : IsElemAbelian q Q)
    (hAnormQ : A ≤ normSub Q)
    (hQ_irred : ∀ K ≤ Q, A ≤ normSub K → K = ⊥ ∨ K = Q)
    (hE0_le_A : E₀ ≤ A)
    (hE0_cent_A : E₀ ≤ Subgroup.centralizer (A : Set G)) :
    Nat.card ↥(E₀ ⊓ P) ≤ Nat.card ↥(E₀ ⊓ P ⊓ Subgroup.centralizer (Q : Set G)) * p := by
  let _ : Fact q.Prime := ⟨hQ.1⟩
  let _ : CommGroup Q := hQ.toCommGroup
  have hpow_add : ∀ v : Additive Q, q • v = 0 := by
    intro v
    apply Additive.toMul.injective
    apply Subtype.ext
    change (Additive.toMul v).1 ^ q = 1
    exact hQ.2.2.1 (Additive.toMul v).1 (Additive.toMul v).2
  let _ : Module (ZMod q) (Additive Q) := zmodModuleOfPow hQ.1 hpow_add
  have hsmul : ∀ (c : ZMod q) (v : Additive Q), c • v = c.val • v := fun _ _ => rfl
  let act := conjLinHom Q hsmul rfl
  let S_gen : Set (Module.End (ZMod q) (Additive Q)) :=
    Set.range (fun e : E₀ => act ⟨e.1, hAnormQ (hE0_le_A e.2)⟩)
  let R : Subring (Module.End (ZMod q) (Additive Q)) := Subring.closure S_gen
  have hR_comm_A : ∀ f ∈ R, ∀ a : A,
      f * act ⟨a.1, hAnormQ a.2⟩ = act ⟨a.1, hAnormQ a.2⟩ * f := by
    intro f hf
    refine Subring.closure_induction (p := fun f _ =>
      ∀ a : A, f * act ⟨a.1, hAnormQ a.2⟩ = act ⟨a.1, hAnormQ a.2⟩ * f) ?_ ?_ ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨e, rfl⟩ a
      rw [← map_mul, ← map_mul]
      congr 1
      apply Subtype.ext
      exact (hE0_cent_A e.2 a.1 a.2).symm
    · intro a; simp
    · intro a; simp
    · intro x y _ _ hx hy a; simp [add_mul, mul_add, hx a, hy a]
    · intro x _ hx a; simp [hx a]
    · intro x y _ _ hx hy a
      calc (x * y) * act ⟨a.1, hAnormQ a.2⟩ = x * (y * act ⟨a.1, hAnormQ a.2⟩) := mul_assoc _ _ _
        _ = x * (act ⟨a.1, hAnormQ a.2⟩ * y) := by rw [hy a]
        _ = (x * act ⟨a.1, hAnormQ a.2⟩) * y := (mul_assoc _ _ _).symm
        _ = (act ⟨a.1, hAnormQ a.2⟩ * x) * y := by rw [hx a]
        _ = act ⟨a.1, hAnormQ a.2⟩ * (x * y) := mul_assoc _ _ _
  have hR_comm : ∀ f ∈ R, ∀ g ∈ R, f * g = g * f := by
    intro f hf g hg
    refine Subring.closure_induction (p := fun g _ => f * g = g * f) ?_ ?_ ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨e, rfl⟩
      exact hR_comm_A f hf ⟨e.1, hE0_le_A e.2⟩
    · simp
    · simp
    · intro x y _ _ hx hy; simp [add_mul, mul_add, hx, hy]
    · intro x _ hx; simp [hx]
    · intro x y _ _ hx hy
      calc f * (x * y) = (f * x) * y := (mul_assoc _ _ _).symm
        _ = (x * f) * y := by rw [hx]
        _ = x * (f * y) := mul_assoc _ _ _
        _ = x * (y * f) := by rw [hy]
        _ = (x * y) * f := (mul_assoc _ _ _).symm
  have hR_inj : ∀ f ∈ R, f ≠ 0 → Function.Injective f := by
    intro f hf hf0
    let Kf : Subgroup G :=
      { carrier := {x : G | ∃ hx : x ∈ Q, f (Additive.ofMul ⟨x, hx⟩) = 0}
        mul_mem' := fun {x y} ⟨hx, hfx⟩ ⟨hy, hfy⟩ =>
          ⟨Q.mul_mem hx hy, by
            have hadd : Additive.ofMul (⟨x * y, Q.mul_mem hx hy⟩ : Q) =
                Additive.ofMul ⟨x, hx⟩ + Additive.ofMul ⟨y, hy⟩ := rfl
            rw [hadd, map_add, hfx, hfy, add_zero]⟩
        one_mem' := ⟨Q.one_mem, map_zero f⟩
        inv_mem' := fun {x} ⟨hx, hfx⟩ =>
          ⟨Q.inv_mem hx, by
            have hneg : Additive.ofMul (⟨x⁻¹, Q.inv_mem hx⟩ : Q) =
                -(Additive.ofMul ⟨x, hx⟩) := rfl
            rw [hneg, map_neg, hfx, neg_zero]⟩ }
    have hKf_le : Kf ≤ Q := fun _ hx => hx.1
    have hA_norm_Kf : A ≤ normSub Kf := by
      intro a ha
      rw [Subgroup.mem_normalizer_iff]
      have hca := hR_comm_A f hf ⟨a, ha⟩
      have hcai := hR_comm_A f hf ⟨a⁻¹, A.inv_mem ha⟩
      intro x
      constructor
      · rintro ⟨hxQ, hfx⟩
        have haxQ : a * x * a⁻¹ ∈ Q := (Subgroup.mem_normalizer_iff.mp (hAnormQ ha) x).mp hxQ
        refine ⟨haxQ, ?_⟩
        have hv : Additive.ofMul (⟨a * x * a⁻¹, haxQ⟩ : Q) =
            act ⟨a, hAnormQ ha⟩ (Additive.ofMul ⟨x, hxQ⟩) := rfl
        rw [hv]
        have h1 := congrArg (fun h : Module.End (ZMod q) (Additive Q) => h (Additive.ofMul ⟨x, hxQ⟩)) hca
        change f (act ⟨a, hAnormQ ha⟩ (Additive.ofMul ⟨x, hxQ⟩)) =
          act ⟨a, hAnormQ ha⟩ (f (Additive.ofMul ⟨x, hxQ⟩)) at h1
        rw [h1, hfx, map_zero]
      · rintro ⟨haxQ, hfax⟩
        have hxQ : x ∈ Q := (Subgroup.mem_normalizer_iff.mp (hAnormQ ha) x).mpr haxQ
        refine ⟨hxQ, ?_⟩
        have hv : Additive.ofMul (⟨x, hxQ⟩ : Q) =
            act ⟨a⁻¹, hAnormQ (A.inv_mem ha)⟩ (Additive.ofMul ⟨a * x * a⁻¹, haxQ⟩) := by
          apply Additive.toMul.injective; apply Subtype.ext
          change x = a⁻¹ * (a * x * a⁻¹) * a⁻¹⁻¹; group
        rw [hv]
        have h1 := congrArg (fun h : Module.End (ZMod q) (Additive Q) =>
          h (Additive.ofMul ⟨a * x * a⁻¹, haxQ⟩)) hcai
        change f (act ⟨a⁻¹, hAnormQ (A.inv_mem ha)⟩ (Additive.ofMul ⟨a * x * a⁻¹, haxQ⟩)) =
          act ⟨a⁻¹, hAnormQ (A.inv_mem ha)⟩ (f (Additive.ofMul ⟨a * x * a⁻¹, haxQ⟩)) at h1
        rw [h1, hfax, map_zero]
    rcases hQ_irred Kf hKf_le hA_norm_Kf with hbot | htop
    · intro v₁ v₂ hv
      have hsub : f (v₁ - v₂) = 0 := by rw [map_sub, hv, sub_self]
      have hmem : (Additive.toMul (v₁ - v₂)).1 ∈ Kf := ⟨(Additive.toMul (v₁ - v₂)).2, hsub⟩
      rw [hbot, Subgroup.mem_bot] at hmem
      have h0 : v₁ - v₂ = 0 := Additive.toMul.injective (Subtype.ext hmem)
      exact sub_eq_zero.mp h0
    · exfalso; apply hf0
      refine LinearMap.ext fun v => ?_
      have hmem : (Additive.toMul v).1 ∈ Kf := htop.symm ▸ (Additive.toMul v).2
      exact hmem.2
  have h10 : (1 : Module.End (ZMod q) (Additive Q)) ≠ 0 := by
    obtain ⟨x, hxQ, hx1⟩ : ∃ x ∈ Q, x ≠ 1 := by
      by_contra h
      apply hQ.2.2.2
      rw [eq_bot_iff]
      intro x hx
      by_contra hx1
      exact h ⟨x, hx, hx1⟩
    intro h10
    have hval := congrArg (fun r : Module.End (ZMod q) (Additive Q) =>
      (Additive.toMul (r (Additive.ofMul ⟨x, hxQ⟩))).1) h10
    change x = 1 at hval
    exact hx1 hval
  have hR_nzd : ∀ f ∈ R, ∀ g ∈ R, f * g = 0 → f = 0 ∨ g = 0 := by
    intro f hf g _ hfg
    by_cases hf0 : f = 0
    · exact Or.inl hf0
    · right
      have hinj := hR_inj f hf hf0
      refine LinearMap.ext fun v => ?_
      apply hinj
      have h1 := congrArg (fun r : Module.End (ZMod q) (Additive Q) => r v) hfg
      change f (g v) = 0 at h1
      change f (g v) = f 0
      rw [h1, map_zero]
  let F := E₀ ⊓ P
  let K := E₀ ⊓ P ⊓ Subgroup.centralizer (Q : Set G)
  let ψ : F →* Module.End (ZMod q) (Additive Q) :=
    act.comp (Subgroup.inclusion (fun _ hx => hAnormQ (hE0_le_A hx.1)))
  have hψR : ∀ x : F, ψ x ∈ R := fun x => Subring.subset_closure ⟨⟨x.1, x.2.1⟩, rfl⟩
  have hker_eq : ψ.ker = K.subgroupOf F := by
    ext x
    simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
    constructor
    · intro hx
      exact ⟨x.2, (conjLinHom_eq_one_iff Q hsmul rfl ⟨x.1, hAnormQ (hE0_le_A x.2.1)⟩).mp hx⟩
    · intro hx
      exact (conjLinHom_eq_one_iff Q hsmul rfl ⟨x.1, hAnormQ (hE0_le_A x.2.1)⟩).mpr hx.2
  exact elemAbelian_index_le_prime_of_subring R hR_comm h10 hR_nzd hP.1
    (fun x hx => hP.2.2.1 x hx.2) inf_le_left ψ hψR hker_eq

/- Helper lemmas on `derivedSeries` and `SRData` -/

lemma map_derivedSeries_of_surjective {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hf : Function.Surjective f) (n : ℕ) :
    (derivedSeries G n).map f = derivedSeries H n := by
  induction n with
  | zero =>
    rw [derivedSeries_zero, derivedSeries_zero, Subgroup.map_top_of_surjective f hf]
  | succ n ih =>
    rw [derivedSeries_succ, derivedSeries_succ, Subgroup.map_commutator, ih]

lemma map_derivedSeries_le {G H : Type*} [Group G] [Group H]
    (f : G →* H) (n : ℕ) :
    (derivedSeries G n).map f ≤ derivedSeries H n := by
  induction n with
  | zero =>
    rw [derivedSeries_zero, derivedSeries_zero]; exact le_top
  | succ n ih =>
    rw [derivedSeries_succ, derivedSeries_succ, Subgroup.map_commutator]
    exact Subgroup.commutator_mono ih ih

lemma derivedSeries_card_congr {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (n : ℕ) :
    Nat.card (derivedSeries G n) = Nat.card (derivedSeries H n) := by
  rw [← map_derivedSeries_of_surjective e.toMonoidHom e.surjective n]
  exact Nat.card_congr ((derivedSeries G n).equivMapOfInjective e.toMonoidHom e.injective).toEquiv

/-- In a `σ`-reduced group, `derivedSeries G k ≤ d.subProd (d.primes.drop k)`. -/
lemma SRData.srData_derivedSeries_le_drop {G : Type} [Group G] [Finite G] (d : SRData G) :
    ∀ k : ℕ, derivedSeries G k ≤ d.subProd (d.primes.drop k) := by
  intro k
  induction k with
  | zero =>
    rw [derivedSeries_zero, List.drop_zero, d.subProd_primes_eq_top]
  | succ k ih =>
    rw [derivedSeries_succ]
    by_cases hk : k < d.primes.length
    · let p := d.primes[k]
      let P := d.sylow p
      let N := d.subProd (d.primes.drop (k + 1))
      have hdrop : d.primes.drop k = p :: d.primes.drop (k + 1) := List.drop_eq_getElem_cons hk
      have hNk : d.subProd (d.primes.drop k) = P ⊔ N := by
        rw [hdrop]; rfl
      have hPnormN : P ≤ normSub N := by
        intro g hg
        rw [Subgroup.mem_normalizer_iff]
        have hstep : ∀ l : List ℕ, (∀ q ∈ l, ∃ j, ∃ (hj : j < d.primes.length), k < j ∧ d.primes[j] = q) →
            g ∈ normSub (d.subProd l) := by
          intro l hl
          induction l with
          | nil =>
            rw [Subgroup.mem_normalizer_iff]; intro x; simp [SRData.subProd]
          | cons a t iht =>
            obtain ⟨j, hj, hkj, hja⟩ := hl a List.mem_cons_self
            have hga : g ∈ normSub (d.sylow a) := by
              rw [← hja]; exact d.normalizes hk hj hkj hg
            have hgt : g ∈ normSub (d.subProd t) := iht (fun q hq => hl q (List.mem_cons_of_mem a hq))
            rw [Subgroup.mem_normalizer_iff] at hga hgt ⊢
            intro x
            constructor
            · intro hx
              have hle : d.sylow a ⊔ d.subProd t ≤
                  (d.sylow a ⊔ d.subProd t).comap (MulAut.conj g).toMonoidHom :=
                sup_le (fun u hu => Subgroup.mem_sup_left ((hga u).mp hu))
                  (fun u hu => Subgroup.mem_sup_right ((hgt u).mp hu))
              exact hle hx
            · intro hx
              have hle : d.sylow a ⊔ d.subProd t ≤
                  (d.sylow a ⊔ d.subProd t).comap (MulAut.conj g⁻¹).toMonoidHom :=
                sup_le
                  (fun u hu => Subgroup.mem_sup_left (by
                    have := (hga (g⁻¹ * u * g)).mpr (by simpa [mul_assoc] using hu)
                    simpa [MulAut.conj_apply, inv_inv] using this))
                  (fun u hu => Subgroup.mem_sup_right (by
                    have := (hgt (g⁻¹ * u * g)).mpr (by simpa [mul_assoc] using hu)
                    simpa [MulAut.conj_apply, inv_inv] using this))
              have := hle hx
              simpa [SRData.subProd, MulAut.conj_apply, mul_assoc] using this
        apply hstep
        intro q hq
        obtain ⟨m, hm, hmq⟩ := List.getElem_of_mem hq
        have hlt : k + 1 + m < d.primes.length := by simp at hm; omega
        exact ⟨k + 1 + m, hlt, by omega, by simpa [List.getElem_drop] using hmq⟩
      have hcomm_le : ⁅P ⊔ N, P ⊔ N⁆ ≤ N := by
        let PN : Subgroup G :=
          { carrier := {z : G | ∃ x ∈ P, ∃ y ∈ N, z = x * y}
            mul_mem' := by
              rintro _ _ ⟨x₁, hx₁, y₁, hy₁, rfl⟩ ⟨x₂, hx₂, y₂, hy₂, rfl⟩
              have hy₁' : x₂⁻¹ * y₁ * x₂ ∈ N :=
                by simpa [inv_inv] using (Subgroup.mem_normalizer_iff.mp (hPnormN (P.inv_mem hx₂)) y₁).mp hy₁
              refine ⟨x₁ * x₂, P.mul_mem hx₁ hx₂, (x₂⁻¹ * y₁ * x₂) * y₂, N.mul_mem hy₁' hy₂, ?_⟩
              group
            one_mem' := ⟨1, P.one_mem, 1, N.one_mem, (mul_one 1).symm⟩
            inv_mem' := by
              rintro _ ⟨x, hx, y, hy, rfl⟩
              have hy' : x * y⁻¹ * x⁻¹ ∈ N :=
                (Subgroup.mem_normalizer_iff.mp (hPnormN hx) y⁻¹).mp (N.inv_mem hy)
              refine ⟨x⁻¹, P.inv_mem hx, x * y⁻¹ * x⁻¹, hy', ?_⟩
              group }
        have hle_PN : P ⊔ N ≤ PN := sup_le
          (fun x hx => ⟨x, hx, 1, N.one_mem, (mul_one x).symm⟩)
          (fun y hy => ⟨1, P.one_mem, y, hy, (one_mul y).symm⟩)
        rw [Subgroup.commutator_le]
        intro g₁ hg₁ g₂ hg₂
        obtain ⟨x₁, hx₁, y₁, hy₁, rfl⟩ := hle_PN hg₁
        obtain ⟨x₂, hx₂, y₂, hy₂, rfl⟩ := hle_PN hg₂
        have hc : x₁ * x₂ = x₂ * x₁ := (d.elem p (List.getElem_mem hk)).2.1 x₁ hx₁ x₂ hx₂
        have h1 : x₁ * y₁ * x₁⁻¹ ∈ N := (Subgroup.mem_normalizer_iff.mp (hPnormN hx₁) y₁).mp hy₁
        have h2 : (x₁ * x₂) * (y₂ * y₁⁻¹) * (x₁ * x₂)⁻¹ ∈ N :=
          (Subgroup.mem_normalizer_iff.mp (hPnormN (P.mul_mem hx₁ hx₂)) (y₂ * y₁⁻¹)).mp
            (N.mul_mem hy₂ (N.inv_mem hy₁))
        have h3 : x₂ * y₂⁻¹ * x₂⁻¹ ∈ N :=
          (Subgroup.mem_normalizer_iff.mp (hPnormN hx₂) y₂⁻¹).mp (N.inv_mem hy₂)
        have hprod : ⁅x₁ * y₁, x₂ * y₂⁆ =
            (x₁ * y₁ * x₁⁻¹) * ((x₁ * x₂) * (y₂ * y₁⁻¹) * (x₁ * x₂)⁻¹) * (x₂ * y₂⁻¹ * x₂⁻¹) := by
          simp only [commutatorElement_def, mul_inv_rev]
          have h12 : x₁⁻¹ * x₂⁻¹ = x₂⁻¹ * x₁⁻¹ := by
            rw [← mul_inv_rev, ← mul_inv_rev, hc]
          calc x₁ * y₁ * (x₂ * y₂) * (y₁⁻¹ * x₁⁻¹) * (y₂⁻¹ * x₂⁻¹)
              = x₁ * y₁ * x₁⁻¹ * (x₁ * x₂ * (y₂ * y₁⁻¹)) * ((x₁⁻¹ * x₂⁻¹) * x₂) * y₂⁻¹ * x₂⁻¹ := by group
            _ = x₁ * y₁ * x₁⁻¹ * (x₁ * x₂ * (y₂ * y₁⁻¹)) * ((x₂⁻¹ * x₁⁻¹) * x₂) * y₂⁻¹ * x₂⁻¹ := by rw [h12]
            _ = (x₁ * y₁ * x₁⁻¹) * ((x₁ * x₂) * (y₂ * y₁⁻¹) * (x₂⁻¹ * x₁⁻¹)) * (x₂ * y₂⁻¹ * x₂⁻¹) := by group
        rw [hprod]
        exact N.mul_mem (N.mul_mem h1 h2) h3
      exact (Subgroup.commutator_mono ih ih).trans (by rw [hNk]; exact hcomm_le)
    · have hnil : d.primes.drop k = [] := List.drop_eq_nil_of_le (Nat.le_of_not_lt hk)
      have hnil1 : d.primes.drop (k + 1) = [] := List.drop_eq_nil_of_le (by omega)
      rw [hnil] at ih
      rw [hnil1]
      simp only [SRData.subProd, List.foldr_nil] at ih ⊢
      exact (Subgroup.commutator_mono ih ih).trans (by simp)

lemma SRData.srData_derivedSeries_length_eq_bot {G : Type} [Group G] [Finite G] (d : SRData G) :
    derivedSeries G d.primes.length = ⊥ := by
  have h := d.srData_derivedSeries_le_drop d.primes.length
  rw [List.drop_length] at h
  exact eq_bot_iff.mpr h

lemma SRData.srData_layerPrimes_eq_nil_of_ge {G : Type} [Group G] [Finite G] (d : SRData G)
    {k : ℕ} (hk : d.primes.length ≤ k) : d.layerPrimes k = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro p hp
  have h1 := (d.mem_layerPrimes_iff k p).mp hp
  have hbot : derivedSeries G k = ⊥ :=
    eq_bot_iff.mpr ((derivedSeries_antitone G hk).trans (le_of_eq d.srData_derivedSeries_length_eq_bot))
  rw [hbot] at h1
  exact (d.elem p h1.1).2.2.2 (eq_bot_iff.mpr h1.2.1)

/-- Number of primes `q` in `derivedSeries G (s + 1)` whose Sylow subgroup is not centralized by `d.sylow p`. -/
noncomputable def nonCentralCount {G : Type} [Group G] [Finite G] (d : SRData G) (s p : ℕ) : ℕ :=
  (d.primes.filter (fun q =>
    decide (d.sylow q ≤ derivedSeries G (s + 1) ∧
      ¬ d.sylow p ≤ Subgroup.centralizer (d.sylow q : Set G)))).length

/-- Deleting a normal Sylow subgroup `Q = d.sylow q` yields a complement `L` with `SRData L`
and exact prime-factor tracking on every derived subgroup. -/
lemma SRData.srData_eraseNormal {G : Type} [Group G] [Finite G] (d : SRData G)
    {q : ℕ} (hq : q ∈ d.primes) (hQnorm : (d.sylow q).Normal) :
    ∃ (L : Subgroup G) (dL : SRData L),
      L ⊔ d.sylow q = ⊤ ∧
      L ⊓ d.sylow q = ⊥ ∧
      dL.primes = d.primes.erase q ∧
      (∀ r ∈ d.primes.erase q, d.sylow r ≤ L ∧ dL.sylow r = (d.sylow r).subgroupOf L) ∧
      (∀ i : ℕ, ∀ r ∈ d.primes.erase q, dL.sylow r ≤ derivedSeries L i ↔ d.sylow r ≤ derivedSeries G i) ∧
      (∀ i : ℕ, (Nat.card (derivedSeries L i)).primeFactors =
        (Nat.card (derivedSeries G i)).primeFactors.erase q) ∧
      (∀ i : ℕ, dL.layerPrimes i = (d.layerPrimes i).erase q) := by
  let d' := d.moveNormalToEnd hq hQnorm
  have hd'_primes : d'.primes = d.primes.erase q ++ [q] := rfl
  have hd'_sylow : d'.sylow = d.sylow := rfl
  let l := d.primes.erase q
  let L : Subgroup G := d'.subProd l
  have hl_sub : List.Sublist l d'.primes := by
    rw [hd'_primes]; exact List.sublist_append_left l [q]
  have hLcard : Nat.card L = (l.map (fun r => Nat.card (d.sylow r))).prod := by
    simpa [L, hd'_sylow] using d'.card_subProd_of_sublist hl_sub
  have hq_not_l : q ∉ l := List.Nodup.not_mem_erase d.nodup
  have hcop : Nat.Coprime (Nat.card L) (Nat.card (d.sylow q)) := by
    rw [hLcard]
    refine Nat.coprime_list_prod_left_iff.mpr ?_
    intro x hx
    rcases List.mem_map.mp hx with ⟨r, hr, rfl⟩
    have hr_mem : r ∈ d.primes := List.mem_of_mem_erase hr
    have hrq : r ≠ q := fun h => hq_not_l (h ▸ hr)
    exact (d.elem r hr_mem).coprime_of_ne (d.elem q hq) hrq
  have hLnormQ : L ≤ normSub (d.sylow q) := fun g _ => by
    rw [Subgroup.mem_normalizer_iff]
    intro x
    constructor
    · exact fun hx => hQnorm.conj_mem x hx g
    · intro hgx
      simpa [mul_assoc] using hQnorm.conj_mem (g * x * g⁻¹) hgx g⁻¹
  have hsup_card : Nat.card ↥(L ⊔ d.sylow q) = Nat.card G := by
    rw [card_sup_of_normalizes_coprime hLnormQ hcop, hLcard, d.card_eq]
    have hperm : (l ++ [q]).Perm d.primes :=
      (List.perm_append_singleton q l).trans (List.perm_cons_erase hq).symm
    have hprod := (hperm.map (fun r => Nat.card (d.sylow r))).prod_eq
    simpa [List.map_append, List.prod_append] using hprod
  have hsup_top : L ⊔ d.sylow q = ⊤ := Subgroup.eq_top_of_le_card (L ⊔ d.sylow q) (le_of_eq hsup_card.symm)
  have hinf_bot : L ⊓ d.sylow q = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxL, hxQ⟩
    have hd1 : orderOf x ∣ Nat.card L := L.orderOf_dvd_natCard hxL
    have hd2 : orderOf x ∣ Nat.card (d.sylow q) := (d.sylow q).orderOf_dvd_natCard hxQ
    have h1 : orderOf x = 1 := Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2)
    exact orderOf_eq_one_iff.mp h1
  have hr_le_L : ∀ r ∈ l, d.sylow r ≤ L := fun r hr => d'.sylow_le_subProd hr
  have hcard_sub : ∀ r ∈ l, Nat.card ((d.sylow r).subgroupOf L) = Nat.card (d.sylow r) := by
    intro r hr
    have hmap := Subgroup.map_subgroupOf_eq_of_le (hr_le_L r hr)
    conv_rhs => rw [← hmap]
    exact Nat.card_congr (((d.sylow r).subgroupOf L).equivMapOfInjective L.subtype Subtype.val_injective).toEquiv
  have hl_len : l.length = (d.primes.erase q).length := rfl
  let dL : SRData L :=
    { primes := l
      nodup := d.nodup.erase q
      sylow := fun r => (d.sylow r).subgroupOf L
      elem := fun r hr => by
        have hrel := d.elem r (List.mem_of_mem_erase hr)
        refine ⟨hrel.1, fun x hx y hy => Subtype.ext (hrel.2.1 x.1 hx y.1 hy),
          fun x hx => Subtype.ext (by simpa using hrel.2.2.1 x.1 hx), ?_⟩
        intro hbot
        apply hrel.2.2.2
        have hmap := Subgroup.map_subgroupOf_eq_of_le (hr_le_L r hr)
        rw [← hmap, hbot, Subgroup.map_bot]
      normalizes := fun {i j} hi hj hij => by
        have hi' : i < d'.primes.length := by rw [hd'_primes, List.length_append, List.length_singleton, ← hl_len]; omega
        have hj' : j < d'.primes.length := by rw [hd'_primes, List.length_append, List.length_singleton, ← hl_len]; omega
        have hpi : d'.primes[i] = l[i] := List.getElem_append_left hi
        have hpj : d'.primes[j] = l[j] := List.getElem_append_left hj
        intro x hx
        rw [Subgroup.mem_normalizer_iff]
        intro y
        have hn := d'.normalizes hi' hj' hij
        rw [hpi, hpj, hd'_sylow] at hn
        exact Subgroup.mem_normalizer_iff.mp (hn hx) y.1
      card_eq := by
        rw [hLcard]
        congr 1
        apply List.map_congr_left
        intro r hr
        exact (hcard_sub r hr).symm
      irred := fun i hi K0 hK0 hK0norm => by
        have hi' : i < d'.primes.length := by rw [hd'_primes, List.length_append, List.length_singleton, ← hl_len]; omega
        have hpi : d'.primes[i] = l[i] := List.getElem_append_left hi
        let K : Subgroup G := K0.map L.subtype
        have hK_le : K ≤ d'.sylow d'.primes[i] := by
          rw [hpi, hd'_sylow]
          rintro _ ⟨x, hx, rfl⟩; exact hK0 hx
        have hK_norm : ∀ (j : ℕ) (hj : j < d'.primes.length), j < i →
            d'.sylow d'.primes[j] ≤ normSub K := by
          intro j hj hji
          have hj_l : j < l.length := by omega
          have hpj : d'.primes[j] = l[j] := List.getElem_append_left hj_l
          rw [hpj, hd'_sylow]
          intro g hg
          have hgL : g ∈ L := hr_le_L l[j] (List.getElem_mem hj_l) hg
          have hn := Subgroup.mem_normalizer_iff.mp (hK0norm j hj_l hji (x := ⟨g, hgL⟩) hg)
          rw [Subgroup.mem_normalizer_iff]
          intro x
          constructor
          · rintro ⟨a, ha, rfl⟩
            exact ⟨⟨g, hgL⟩ * a * ⟨g, hgL⟩⁻¹, (hn a).mp ha, rfl⟩
          · rintro ⟨a, ha, hax⟩
            have hgxL : g * x * g⁻¹ ∈ L := hax ▸ a.2
            have hxL : x ∈ L := by
              have : x = g⁻¹ * (g * x * g⁻¹) * g := by group
              rw [this]; exact L.mul_mem (L.mul_mem (L.inv_mem hgL) hgxL) hgL
            have ha_eq : a = ⟨g, hgL⟩ * ⟨x, hxL⟩ * ⟨g, hgL⟩⁻¹ := Subtype.ext hax
            rw [ha_eq] at ha
            exact ⟨⟨x, hxL⟩, (hn ⟨x, hxL⟩).mpr ha, rfl⟩
        rcases d'.irred i hi' K hK_le hK_norm with hbot | htop
        · left
          rw [eq_bot_iff]
          intro x hx
          have : (x : G) ∈ K := ⟨x, hx, rfl⟩
          rw [hbot, Subgroup.mem_bot] at this
          exact Subtype.ext this
        · right
          apply le_antisymm hK0
          intro x hx
          have hxK : (x : G) ∈ K := by
            rw [htop, hpi, hd'_sylow]; exact hx
          rcases hxK with ⟨a, ha, hax⟩
          exact (Subtype.ext hax) ▸ ha }
  let π : G →* G ⧸ d.sylow q := QuotientGroup.mk' (d.sylow q)
  let φ : L →* G ⧸ d.sylow q := π.comp L.subtype
  have hφ_inj : Function.Injective φ := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro x hx
    have hxQ : (x : G) ∈ d.sylow q := (QuotientGroup.eq_one_iff _).mp hx
    have : (x : G) ∈ L ⊓ d.sylow q := ⟨x.2, hxQ⟩
    rw [hinf_bot, Subgroup.mem_bot] at this
    exact Subtype.ext this
  have hφ_surj : Function.Surjective φ := by
    have hcard_eq : Nat.card L = Nat.card (G ⧸ d.sylow q) := by
      have h1 := Subgroup.card_mul_index (d.sylow q)
      rw [Subgroup.index_eq_card] at h1
      have h2 : Nat.card (d.sylow q) * Nat.card L = Nat.card G := by
        rw [mul_comm, ← card_sup_of_normalizes_coprime hLnormQ hcop, hsup_card]
      exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (h2.trans h1.symm)
    have hrange_top : φ.range = ⊤ := by
      apply Subgroup.eq_top_of_le_card
      rw [← hcard_eq]
      exact le_of_eq (Nat.card_congr (MonoidHom.ofInjective hφ_inj).toEquiv)
    intro y
    have hy : y ∈ φ.range := hrange_top.symm ▸ Subgroup.mem_top y
    exact hy
  let eLQ : L ≃* G ⧸ d.sylow q := MulEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
  have hiff : ∀ (i : ℕ), ∀ r ∈ l, dL.sylow r ≤ derivedSeries L i ↔ d.sylow r ≤ derivedSeries G i := by
    intro i r hr
    constructor
    · intro hle x hx
      have hxL : x ∈ L := hr_le_L r hr hx
      have hmem : (⟨x, hxL⟩ : L) ∈ derivedSeries L i := hle hx
      exact map_derivedSeries_le L.subtype i ⟨⟨x, hxL⟩, hmem, rfl⟩
    · intro hle x hx
      have hmap : (derivedSeries L i).map eLQ.toMonoidHom = (derivedSeries G i).map π := by
        rw [map_derivedSeries_of_surjective eLQ.toMonoidHom eLQ.surjective i,
          map_derivedSeries_of_surjective π (QuotientGroup.mk'_surjective _) i]
      have hπx : π x.1 ∈ (derivedSeries G i).map π := ⟨x.1, hle hx, rfl⟩
      rw [← hmap] at hπx
      rcases hπx with ⟨y, hy, hyx⟩
      exact (eLQ.injective hyx) ▸ hy
  have hpf : ∀ i : ℕ, (Nat.card (derivedSeries L i)).primeFactors =
      (Nat.card (derivedSeries G i)).primeFactors.erase q := by
    intro i
    rw [dL.normal_primeFactors_eq (derivedSeries L i), d.normal_primeFactors_eq (derivedSeries G i)]
    ext r
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_erase]
    constructor
    · rintro ⟨hrl, hle⟩
      refine ⟨fun h => hq_not_l (h ▸ hrl), List.mem_of_mem_erase hrl, (hiff i r hrl).mp hle⟩
    · rintro ⟨hrq, hrG, hle⟩
      have hrl : r ∈ l := (List.mem_erase_of_ne hrq).mpr hrG
      exact ⟨hrl, (hiff i r hrl).mpr hle⟩
  have hlayer : ∀ i : ℕ, dL.layerPrimes i = (d.layerPrimes i).erase q := by
    intro i
    have aux : ∀ xs : List ℕ, xs.Nodup → (∀ r ∈ xs, r ∈ d.primes) →
        (xs.erase q).filter (fun r => decide (dL.sylow r ≤ derivedSeries L i ∧ ¬ dL.sylow r ≤ derivedSeries L (i + 1))) =
        (xs.filter (fun r => decide (d.sylow r ≤ derivedSeries G i ∧ ¬ d.sylow r ≤ derivedSeries G (i + 1)))).erase q := by
      intro xs hnod hsub
      induction xs with
      | nil => simp
      | cons a t ih =>
        have ha_not_t : a ∉ t := (List.nodup_cons.mp hnod).1
        have htnod : t.Nodup := (List.nodup_cons.mp hnod).2
        have htsub : ∀ r ∈ t, r ∈ d.primes := fun r hr => hsub r (List.mem_cons_of_mem a hr)
        by_cases haq : a = q
        · subst a
          simp only [List.erase_cons_head, List.filter_cons]
          have hq_not_tf : q ∉ t.filter (fun r => decide (d.sylow r ≤ derivedSeries G i ∧ ¬ d.sylow r ≤ derivedSeries G (i + 1))) :=
            fun h => ha_not_t (List.mem_filter.mp h).1
          have h_erase_t : t.erase q = t := List.erase_of_not_mem ha_not_t
          have hih := ih htnod htsub
          rw [h_erase_t, List.erase_of_not_mem hq_not_tf] at hih
          rw [hih]
          by_cases hcond : decide (d.sylow q ≤ derivedSeries G i ∧ ¬ d.sylow q ≤ derivedSeries G (i + 1)) = true
          · simp only [hcond, ↓reduceIte, List.erase_cons_head]
          · simp only [hcond, Bool.false_eq_true, ↓reduceIte, List.erase_of_not_mem hq_not_tf]
        · have hne : (a == q) = false := beq_false_of_ne haq
          have hal : a ∈ l := (List.mem_erase_of_ne haq).mpr (hsub a List.mem_cons_self)
          have hcond_eq : decide (dL.sylow a ≤ derivedSeries L i ∧ ¬ dL.sylow a ≤ derivedSeries L (i + 1)) =
              decide (d.sylow a ≤ derivedSeries G i ∧ ¬ d.sylow a ≤ derivedSeries G (i + 1)) := by
            simp only [hiff i a hal, hiff (i + 1) a hal]
          simp only [List.erase_cons, hne, Bool.false_eq_true, ↓reduceIte, List.filter_cons, hcond_eq]
          by_cases hcond : decide (d.sylow a ≤ derivedSeries G i ∧ ¬ d.sylow a ≤ derivedSeries G (i + 1)) = true
          · simp only [hcond, ↓reduceIte, List.erase_cons, hne, Bool.false_eq_true]
            exact congrArg (a :: ·) (ih htnod htsub)
          · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
            exact ih htnod htsub
    exact aux d.primes d.nodup (fun _ h => h)
  exact ⟨L, dL, hsup_top, hinf_bot, rfl, fun r hr => ⟨hr_le_L r hr, rfl⟩, hiff, hpf, hlayer⟩

/-- In a finite abelian normal subgroup `M` of a `σ`-reduced group, every Sylow `q`-subgroup
contained in `M` is normal in `G`. -/
lemma SRData.srData_sylow_normal_of_abelian_normal {G : Type} [Group G] [Finite G] (d : SRData G)
    {M : Subgroup G} [M.Normal] (hMab : ∀ x ∈ M, ∀ y ∈ M, x * y = y * x)
    {q : ℕ} (hq : q ∈ d.primes) (hQM : d.sylow q ≤ M) : (d.sylow q).Normal := by
  let lM := d.primes.filter (fun r => decide (d.sylow r ≤ M))
  have hM_eq : M = d.subProd lM := d.normal_eq_subProd M
  have hq_lM : q ∈ lM := List.mem_filter.mpr ⟨hq, decide_eq_true hQM⟩
  let lR := lM.erase q
  let R := d.subProd lR
  have hR_le_M : R ≤ M := d.subProd_le_of_forall (fun r hr =>
    of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_erase hr)).2)
  have hcop_QR : Nat.Coprime (Nat.card (d.sylow q)) (Nat.card R) := by
    have hsub : List.Sublist lR d.primes := (List.erase_sublist).trans List.filter_sublist
    rw [d.card_subProd_of_sublist hsub]
    refine Nat.coprime_list_prod_right_iff.mpr ?_
    intro x hx
    rcases List.mem_map.mp hx with ⟨r, hr, rfl⟩
    have hr_mem : r ∈ d.primes := (List.mem_filter.mp (List.mem_of_mem_erase hr)).1
    have hqr : q ≠ r := fun h => (List.Nodup.not_mem_erase (d.nodup.filter _)) (h ▸ hr)
    exact (d.elem q hq).coprime_of_ne (d.elem r hr_mem) hqr
  have hQ_norm_R : d.sylow q ≤ normSub R := fun g hg => by
    rw [Subgroup.mem_normalizer_iff]
    intro x
    have hcomm : ∀ y ∈ R, g * y * g⁻¹ = y := fun y hy => by
      rw [hMab g (hQM hg) y (hR_le_M hy), mul_inv_cancel_right]
    constructor
    · intro hx; rw [hcomm x hx]; exact hx
    · intro hgx
      have hcomm2 : g⁻¹ * (g * x * g⁻¹) * g = x := by group
      rw [← hcomm2]
      have : g⁻¹ * (g * x * g⁻¹) * g = g * x * g⁻¹ := by
        rw [hMab g⁻¹ (M.inv_mem (hQM hg)) (g * x * g⁻¹) (hR_le_M hgx), inv_mul_cancel_right]
      rwa [this]
  have hQR_card : Nat.card ↥(d.sylow q ⊔ R) = Nat.card M := by
    rw [card_sup_of_normalizes_coprime hQ_norm_R hcop_QR]
    have hsubM : List.Sublist lM d.primes := List.filter_sublist
    have hsubR : List.Sublist lR d.primes := List.erase_sublist.trans hsubM
    rw [hM_eq, d.card_subProd_of_sublist hsubM, d.card_subProd_of_sublist hsubR]
    have hperm : (q :: lR).Perm lM := (List.perm_cons_erase hq_lM).symm
    simpa using (hperm.map (fun r => Nat.card (d.sylow r))).prod_eq
  have hQR_eq_M : d.sylow q ⊔ R = M :=
    Subgroup.eq_of_le_of_card_ge (sup_le hQM hR_le_M) (le_of_eq hQR_card.symm)
  let QR_set : Subgroup G :=
    { carrier := {z : G | ∃ u ∈ d.sylow q, ∃ v ∈ R, z = u * v}
      mul_mem' := by
        rintro _ _ ⟨u₁, hu₁, v₁, hv₁, rfl⟩ ⟨u₂, hu₂, v₂, hv₂, rfl⟩
        refine ⟨u₁ * u₂, (d.sylow q).mul_mem hu₁ hu₂, v₁ * v₂, R.mul_mem hv₁ hv₂, ?_⟩
        calc u₁ * v₁ * (u₂ * v₂) = u₁ * (v₁ * u₂) * v₂ := by group
          _ = u₁ * (u₂ * v₁) * v₂ := by rw [hMab v₁ (hR_le_M hv₁) u₂ (hQM hu₂)]
          _ = u₁ * u₂ * (v₁ * v₂) := by group
      one_mem' := ⟨1, (d.sylow q).one_mem, 1, R.one_mem, (mul_one 1).symm⟩
      inv_mem' := by
        rintro _ ⟨u, hu, v, hv, rfl⟩
        refine ⟨u⁻¹, (d.sylow q).inv_mem hu, v⁻¹, R.inv_mem hv, ?_⟩
        rw [mul_inv_rev, hMab v⁻¹ (M.inv_mem (hR_le_M hv)) u⁻¹ (M.inv_mem (hQM hu))] }
  have hM_le_QR : M ≤ QR_set := by
    rw [← hQR_eq_M]
    exact sup_le (fun u hu => ⟨u, hu, 1, R.one_mem, (mul_one u).symm⟩)
      (fun v hv => ⟨1, (d.sylow q).one_mem, v, hv, (one_mul v).symm⟩)
  constructor
  intro x hx g
  have hgxM : g * x * g⁻¹ ∈ M := ‹M.Normal›.conj_mem x (hQM hx) g
  obtain ⟨u, hu, v, hv, hgx_eq⟩ := hM_le_QR hgxM
  have hpow_q : (g * x * g⁻¹) ^ q = 1 := by
    rw [conj_pow, (d.elem q hq).2.2.1 x hx, mul_one, mul_inv_cancel]
  have hcomm_uv : Commute u v := hMab u (hQM hu) v (hR_le_M hv)
  rw [hgx_eq, hcomm_uv.mul_pow, (d.elem q hq).2.2.1 u hu, one_mul] at hpow_q
  have hv_dvd_q : orderOf v ∣ q := orderOf_dvd_of_pow_eq_one hpow_q
  have hv_dvd_R : orderOf v ∣ Nat.card R := R.orderOf_dvd_natCard hv
  have hcop_qR : Nat.Coprime q (Nat.card R) := by
    obtain ⟨a, ha, hQa⟩ := (d.elem q hq).card_eq_pow
    rw [hQa] at hcop_QR
    exact hcop_QR.coprime_dvd_left (dvd_pow_self q (by omega))
  have hv1 : v = 1 := orderOf_eq_one_iff.mp
    (Nat.eq_one_of_dvd_one (hcop_qR.gcd_eq_one ▸ Nat.dvd_gcd hv_dvd_q hv_dvd_R))
  rw [hgx_eq, hv1, mul_one]
  exact hu

/-- Keller (1995) Lemma 4 (strong inductive form with subgroup `D ≤ U`):
given a `σ`-reduced group `G` and `D ≤ U = d.subProd (d.layerPrimes s)` with
`|D ⊓ P| ≥ p^(t_p + 1)` for every `p ∈ d.layerPrimes s`, there exist `E ≤ D` and
a `σ`-reduced `H ≤ derivedSeries G s ⊓ C_G(E)` preserving all derived-series prime sets
from layer `s` onward while losing at most factor `p^(t_p)` in each `|E ⊓ P|`. -/
lemma keller_lemma4 :
    ∀ (N : ℕ) (G : Type) [Group G] [Finite G] (d : SRData G) (s : ℕ) (D : Subgroup G),
      (Nat.card (derivedSeries G (s + 1))).primeFactors.card = N →
      D ≤ d.subProd (d.layerPrimes s) →
      (∀ p ∈ d.layerPrimes s, p ^ (nonCentralCount d s p + 1) ≤ Nat.card ↥(D ⊓ d.sylow p)) →
      ∃ (E H : Subgroup G),
        E ≤ D ∧
        H ≤ derivedSeries G s ∧
        H ≤ Subgroup.centralizer (E : Set G) ∧
        (∀ p ∈ d.layerPrimes s,
          Nat.card ↥(D ⊓ d.sylow p) ≤ Nat.card ↥(E ⊓ d.sylow p) * p ^ nonCentralCount d s p) ∧
        Nonempty (SRData H) ∧
        (∀ i : ℕ, (Nat.card (derivedSeries H i)).primeFactors =
          (Nat.card (derivedSeries G (s + i))).primeFactors) := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro G _ _ d s D hN hD_le hD_card
    let U := d.subProd (d.layerPrimes s)
    have hU_ab : ∀ x ∈ U, ∀ y ∈ U, x * y = y * x := by
      have hsub_cent : ∀ l : List ℕ, (∀ p ∈ l, p ∈ d.layerPrimes s) →
          ∀ y ∈ d.subProd l, ∀ x ∈ U, x * y = y * x := by
        intro l hl
        have hstep : ∀ y, (∀ p ∈ d.layerPrimes s, y ∈ Subgroup.centralizer (d.sylow p : Set G)) →
            ∀ x ∈ U, x * y = y * x := by
          intro y hy
          have hle : U ≤ Subgroup.centralizer {y} := by
            apply d.subProd_le_of_forall
            intro p hp x hx z hz
            rw [Set.mem_singleton_iff.mp hz]
            exact (hy p hp x hx).symm
          intro x hx
          exact (hle hx y (Set.mem_singleton y)).symm
        intro y hy
        apply hstep y
        intro p hp x hx
        have hle : d.subProd l ≤ Subgroup.centralizer {x} := by
          apply d.subProd_le_of_forall
          intro q hq w hw z hz
          rw [Set.mem_singleton_iff.mp hz]
          exact d.layerPrimes_commute hp (hl q hq) x hx w hw
        exact hle hy x (Set.mem_singleton x)
      intro x hx y hy
      exact hsub_cent (d.layerPrimes s) (fun _ h => h) y hy x hx
    by_cases hN0 : N = 0
    · have hds1_bot : derivedSeries G (s + 1) = ⊥ := by
        have hpf0 : (Nat.card (derivedSeries G (s + 1))).primeFactors = ∅ :=
          Finset.card_eq_zero.mp (hN.trans hN0)
        have hcard1 : Nat.card (derivedSeries G (s + 1)) = 1 := by
          by_contra hne
          obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne
          have hmem : p ∈ (Nat.card (derivedSeries G (s + 1))).primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hp, hdvd, Nat.card_pos.ne'⟩
          rw [hpf0] at hmem; exact Finset.notMem_empty p hmem
        exact Subgroup.card_eq_one.mp hcard1
      have hex_elem : ∀ p ∈ d.layerPrimes s, ∃ x ∈ D ⊓ d.sylow p, orderOf x = p := by
        intro p hp
        have hp_mem : p ∈ d.primes := (d.mem_layerPrimes_iff s p).mp hp |>.1
        have hp_prime : p.Prime := (d.elem p hp_mem).1
        have hcard_ge : p ≤ Nat.card ↥(D ⊓ d.sylow p) :=
          le_trans (by simpa using Nat.pow_le_pow_right hp_prime.pos (Nat.le_add_left 1 _))
            (hD_card p hp)
        have hne_bot : D ⊓ d.sylow p ≠ ⊥ := by
          intro hbot; rw [hbot, Subgroup.card_bot] at hcard_ge
          exact absurd hcard_ge (by have := hp_prime.two_le; omega)
        obtain ⟨x, hx, hx1⟩ : ∃ x ∈ D ⊓ d.sylow p, x ≠ 1 := by
          by_contra h; apply hne_bot; rw [eq_bot_iff]; intro x hx; by_contra hx1; exact h ⟨x, hx, hx1⟩
        have hxp : x ^ p = 1 := (d.elem p hp_mem).2.2.1 x hx.2
        have hord : orderOf x = p := (hp_prime.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hxp)).resolve_left
          (fun h1 => hx1 (orderOf_eq_one_iff.mp h1))
        exact ⟨x, hx, hord⟩
      let xp : ℕ → G := fun p => if hp : p ∈ d.layerPrimes s then Classical.choose (hex_elem p hp) else 1
      have hxp_mem : ∀ p (hp : p ∈ d.layerPrimes s), xp p ∈ D ⊓ d.sylow p := fun p hp => by
        simp only [xp, hp, ↓reduceDIte]; exact (Classical.choose_spec (hex_elem p hp)).1
      have hxp_ord : ∀ p (hp : p ∈ d.layerPrimes s), orderOf (xp p) = p := fun p hp => by
        simp only [xp, hp, ↓reduceDIte]; exact (Classical.choose_spec (hex_elem p hp)).2
      let ls := d.layerPrimes s
      let H : Subgroup G := ls.foldr (fun p acc => Subgroup.zpowers (xp p) ⊔ acc) ⊥
      have hH_le_D : H ≤ D := by
        have aux : ∀ l : List ℕ, (∀ p ∈ l, p ∈ ls) →
            l.foldr (fun p acc => Subgroup.zpowers (xp p) ⊔ acc) ⊥ ≤ D := by
          intro l hl
          induction l with
          | nil => exact bot_le
          | cons a t iht =>
            simp only [List.foldr_cons]
            exact sup_le (Subgroup.zpowers_le.mpr (hxp_mem a (hl a List.mem_cons_self)).1)
              (iht (fun r hr => hl r (List.mem_cons_of_mem a hr)))
        exact aux ls (fun _ h => h)
      have hH_le_U : H ≤ U := hH_le_D.trans hD_le
      have hH_le_ds : H ≤ derivedSeries G s := hH_le_U.trans (d.subProd_le_of_forall
        (fun p hp => (d.mem_layerPrimes_iff s p).mp hp |>.2.1))
      have hH_cent_D : H ≤ Subgroup.centralizer (D : Set G) := fun h hh x hx =>
        hU_ab x (hD_le hx) h (hH_le_U hh)
      have hH_card_aux : ∀ l : List ℕ, l.Nodup → (∀ p ∈ l, p ∈ ls) →
          Nat.card ↥(l.foldr (fun p acc => Subgroup.zpowers (xp p) ⊔ acc) ⊥) = l.prod := by
        intro l hnod hl
        induction l with
        | nil => simp
        | cons a t iht =>
          have ha_ls : a ∈ ls := hl a List.mem_cons_self
          have ha_not_t : a ∉ t := (List.nodup_cons.mp hnod).1
          have ht_nod : t.Nodup := (List.nodup_cons.mp hnod).2
          have ht_ls : ∀ r ∈ t, r ∈ ls := fun r hr => hl r (List.mem_cons_of_mem a hr)
          let K := t.foldr (fun p acc => Subgroup.zpowers (xp p) ⊔ acc) ⊥
          have hK_le_U : K ≤ U := by
            have aux : ∀ m : List ℕ, (∀ r ∈ m, r ∈ ls) →
                m.foldr (fun p acc => Subgroup.zpowers (xp p) ⊔ acc) ⊥ ≤ U := by
              intro m hm
              induction m with
              | nil => exact bot_le
              | cons b u ihu =>
                simp only [List.foldr_cons]
                exact sup_le (Subgroup.zpowers_le.mpr (hD_le (hxp_mem b (hm b List.mem_cons_self)).1))
                  (ihu (fun r hr => hm r (List.mem_cons_of_mem b hr)))
            exact aux t ht_ls
          have hnorm_a : Subgroup.zpowers (xp a) ≤ normSub K := fun g hg => by
            rw [Subgroup.mem_normalizer_iff]
            have hgU : g ∈ U := (Subgroup.zpowers_le.mpr (hD_le (hxp_mem a ha_ls).1)) hg
            intro x
            constructor
            · intro hx; rw [hU_ab g hgU x (hK_le_U hx), mul_inv_cancel_right]; exact hx
            · intro hgx
              have : g⁻¹ * (g * x * g⁻¹) * g = x := by group
              rw [← this, hU_ab g⁻¹ (U.inv_mem hgU) (g * x * g⁻¹) (hK_le_U hgx), inv_mul_cancel_right]
              exact hgx
          have hcard_a : Nat.card (Subgroup.zpowers (xp a)) = a := by
            rw [Nat.card_zpowers, hxp_ord a ha_ls]
          have hcard_K : Nat.card K = t.prod := iht ht_nod ht_ls
          have hcop : Nat.Coprime (Nat.card (Subgroup.zpowers (xp a))) (Nat.card K) := by
            rw [hcard_a, hcard_K]
            refine Nat.coprime_list_prod_right_iff.mpr ?_
            intro r hr
            have ha_pr : a.Prime := (d.elem a ((d.mem_layerPrimes_iff s a).mp ha_ls).1).1
            have hr_pr : r.Prime := (d.elem r ((d.mem_layerPrimes_iff s r).mp (ht_ls r hr)).1).1
            exact (Nat.coprime_primes ha_pr hr_pr).mpr (fun h => ha_not_t (h ▸ hr))
          simp only [List.foldr_cons, List.prod_cons]
          change Nat.card ↥(Subgroup.zpowers (xp a) ⊔ K) = _
          rw [card_sup_of_normalizes_coprime hnorm_a hcop, hcard_a, hcard_K]
      have hH_card : Nat.card H = ls.prod := hH_card_aux ls (d.nodup.filter _) (fun _ h => h)
      have hzp_le_H : ∀ p ∈ ls, Subgroup.zpowers (xp p) ≤ H := by
        have aux : ∀ l : List ℕ, ∀ p ∈ l, Subgroup.zpowers (xp p) ≤
            l.foldr (fun q acc => Subgroup.zpowers (xp q) ⊔ acc) ⊥ := by
          intro l p hp
          induction l with
          | nil => simp at hp
          | cons a t iht =>
            simp only [List.foldr_cons]
            rcases List.mem_cons.mp hp with rfl | hpt
            · exact le_sup_left
            · exact (iht hpt).trans le_sup_right
        exact aux ls
      let dH : SRData H :=
        { primes := ls
          nodup := d.nodup.filter _
          sylow := fun p => (Subgroup.zpowers (xp p)).subgroupOf H
          elem := fun p hp => by
            have hp_pr : p.Prime := (d.elem p ((d.mem_layerPrimes_iff s p).mp hp).1).1
            refine ⟨hp_pr,
              fun x hx y hy => Subtype.ext (hU_ab x.1 (hH_le_U x.2) y.1 (hH_le_U y.2)),
              fun x hx => Subtype.ext (by
                have hxP : x.1 ∈ d.sylow p := (Subgroup.zpowers_le.mpr (hxp_mem p hp).2) hx
                simpa using (d.elem p ((d.mem_layerPrimes_iff s p).mp hp).1).2.2.1 x.1 hxP),
              ?_⟩
            intro hbot
            have hmem : (⟨xp p, hzp_le_H p hp (Subgroup.mem_zpowers _)⟩ : H) ∈
                (Subgroup.zpowers (xp p)).subgroupOf H := Subgroup.mem_zpowers _
            rw [hbot, Subgroup.mem_bot] at hmem
            have hx1 : xp p = 1 := congrArg Subtype.val hmem
            have hord := hxp_ord p hp
            rw [hx1, orderOf_one] at hord
            exact hp_pr.ne_one hord.symm
          normalizes := fun {i j} hi hj _ => fun g _ => by
            rw [Subgroup.mem_normalizer_iff]
            intro x
            have hcomm : g * x * g⁻¹ = x := by
              apply Subtype.ext
              change g.1 * x.1 * g.1⁻¹ = x.1
              rw [hU_ab g.1 (hH_le_U g.2) x.1 (hH_le_U x.2), mul_inv_cancel_right]
            rw [hcomm]
          card_eq := by
            rw [hH_card]
            have hmap : ls.map (fun p => Nat.card ((Subgroup.zpowers (xp p)).subgroupOf H)) = ls := by
              conv_rhs => rw [← List.map_id ls]
              apply List.map_congr_left
              intro p hp
              have h1 := Subgroup.map_subgroupOf_eq_of_le (hzp_le_H p hp)
              have h2 := Nat.card_congr
                (((Subgroup.zpowers (xp p)).subgroupOf H).equivMapOfInjective H.subtype Subtype.val_injective).toEquiv
              rw [h2, h1, Nat.card_zpowers, hxp_ord p hp]; rfl
            rw [hmap]
          irred := fun i hi K0 hK0 _ => by
            set p := ls[i]
            have hp : p ∈ ls := List.getElem_mem hi
            have hp_pr : p.Prime := (d.elem p ((d.mem_layerPrimes_iff s p).mp hp).1).1
            have hPcard : Nat.card ((Subgroup.zpowers (xp p)).subgroupOf H) = p := by
              have h1 := Subgroup.map_subgroupOf_eq_of_le (hzp_le_H p hp)
              have h2 := Nat.card_congr
                (((Subgroup.zpowers (xp p)).subgroupOf H).equivMapOfInjective H.subtype Subtype.val_injective).toEquiv
              rw [h2, h1, Nat.card_zpowers, hxp_ord p hp]
            have hdvd : Nat.card K0 ∣ p := by
              rw [← hPcard]; exact Subgroup.card_dvd_of_le hK0
            rcases hp_pr.eq_one_or_self_of_dvd _ hdvd with h1 | hp_eq
            · exact Or.inl (Subgroup.card_eq_one.mp h1)
            · exact Or.inr (Subgroup.eq_of_le_of_card_ge hK0 (le_of_eq (hPcard.trans hp_eq.symm))) }
      refine ⟨D, H, le_rfl, hH_le_ds, hH_cent_D, ?_, ⟨dH⟩, ?_⟩
      · intro p hp
        have hpos : 0 < p ^ nonCentralCount d s p :=
          pow_pos (d.elem p ((d.mem_layerPrimes_iff s p).mp hp).1).1.pos _
        exact Nat.le_mul_of_pos_right _ hpos
      · intro i
        cases i with
        | zero =>
          rw [derivedSeries_zero, Nat.add_zero, Subgroup.card_top, dH.primeFactors_eq,
            d.normal_primeFactors_eq (derivedSeries G s)]
          ext p
          simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, dH, ls, SRData.layerPrimes]
          constructor
          · rintro ⟨hpG, hle, _⟩; exact ⟨hpG, hle⟩
          · rintro ⟨hpG, hle⟩
            refine ⟨hpG, hle, fun hle1 => ?_⟩
            rw [hds1_bot] at hle1
            exact (d.elem p hpG).2.2.2 (eq_bot_iff.mpr hle1)
        | succ i' =>
          have hH_ab : derivedSeries H (i' + 1) = ⊥ := by
            have h1 : derivedSeries H 1 = ⊥ := by
              rw [derivedSeries_one]
              change ⁅(⊤ : Subgroup H), ⊤⁆ = ⊥
              rw [Subgroup.commutator_eq_bot_iff_le_centralizer]
              intro x _ y _
              apply Subtype.ext
              exact hU_ab y.1 (hH_le_U y.2) x.1 (hH_le_U x.2)
            exact eq_bot_iff.mpr ((derivedSeries_antitone H (Nat.succ_le_succ (Nat.zero_le i'))).trans (le_of_eq h1))
          have hG_bot : derivedSeries G (s + (i' + 1)) = ⊥ :=
            eq_bot_iff.mpr ((derivedSeries_antitone G (by omega : s + 1 ≤ s + (i' + 1))).trans (le_of_eq hds1_bot))
          rw [hH_ab, hG_bot, Subgroup.card_bot, Subgroup.card_bot]
    · have hds1_ne : derivedSeries G (s + 1) ≠ ⊥ := by
        intro hbot
        rw [hbot, Subgroup.card_bot, Nat.primeFactors_one, Finset.card_empty] at hN
        exact hN0 hN.symm
      let S_K := (Finset.range (d.primes.length + 1)).filter (fun k => derivedSeries G k ≠ ⊥)
      have hs1_lt : s + 1 < d.primes.length := by
        by_contra hge
        have hbot : derivedSeries G (s + 1) = ⊥ :=
          eq_bot_iff.mpr ((derivedSeries_antitone G (Nat.le_of_not_lt hge)).trans
            (le_of_eq d.srData_derivedSeries_length_eq_bot))
        exact hds1_ne hbot
      have hSK_ne : S_K.Nonempty := ⟨s + 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hds1_ne⟩⟩
      let K := S_K.max' hSK_ne
      have hK_mem : K ∈ S_K := Finset.max'_mem S_K hSK_ne
      have hK_ne : derivedSeries G K ≠ ⊥ := (Finset.mem_filter.mp hK_mem).2
      have hs1_le_K : s + 1 ≤ K :=
        Finset.le_max' S_K (s + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hds1_ne⟩)
      have hK1_bot : derivedSeries G (K + 1) = ⊥ := by
        by_contra hne
        have hK1_lt : K + 1 < d.primes.length + 1 := by
          by_contra hge
          have hbot : derivedSeries G (K + 1) = ⊥ :=
            eq_bot_iff.mpr ((derivedSeries_antitone G (by omega : d.primes.length ≤ K + 1)).trans
              (le_of_eq d.srData_derivedSeries_length_eq_bot))
          exact hne hbot
        have hle : K + 1 ≤ K :=
          Finset.le_max' S_K (K + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hK1_lt, hne⟩)
        omega
      have hK_card_ne1 : Nat.card (derivedSeries G K) ≠ 1 := fun h => hK_ne (Subgroup.card_eq_one.mp h)
      obtain ⟨q, hq_pr, hq_dvd_K⟩ := Nat.exists_prime_and_dvd hK_card_ne1
      have hq_pf_K : q ∈ (Nat.card (derivedSeries G K)).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hq_pr, hq_dvd_K, Nat.card_pos.ne'⟩
      have hq_mem_and_le : q ∈ d.primes ∧ d.sylow q ≤ derivedSeries G K := by
        rw [d.normal_primeFactors_eq (derivedSeries G K)] at hq_pf_K
        simpa [List.mem_toFinset, List.mem_filter] using hq_pf_K
      have hq_mem : q ∈ d.primes := hq_mem_and_le.1
      have hQ_le_K : d.sylow q ≤ derivedSeries G K := hq_mem_and_le.2
      have hQ_le_s1 : d.sylow q ≤ derivedSeries G (s + 1) :=
        hQ_le_K.trans (derivedSeries_antitone G hs1_le_K)
      have hq_layerK : q ∈ d.layerPrimes K := by
        rw [d.mem_layerPrimes_iff]
        refine ⟨hq_mem, hQ_le_K, fun hle => ?_⟩
        rw [hK1_bot] at hle
        exact (d.elem q hq_mem).2.2.2 (eq_bot_iff.mpr hle)
      have hK_ab : ∀ x ∈ derivedSeries G K, ∀ y ∈ derivedSeries G K, x * y = y * x := by
        intro x hx y hy
        have h1 : ⁅x, y⁆ ∈ derivedSeries G (K + 1) := by
          rw [derivedSeries_succ]; exact Subgroup.commutator_mem_commutator hx hy
        rw [hK1_bot, Subgroup.mem_bot] at h1
        exact commutatorElement_eq_one_iff_mul_comm.mp h1
      have hQ_norm : (d.sylow q).Normal :=
        d.srData_sylow_normal_of_abelian_normal hK_ab hq_mem hQ_le_K
      obtain ⟨L, dL, hLQ_top, hLQ_bot, hdL_primes, hdL_sylow, hdL_ds_iff, hdL_pf, hdL_layer⟩ :=
        d.srData_eraseNormal hq_mem hQ_norm
      have hq_not_s : q ∉ d.layerPrimes s := fun h =>
        ((d.mem_layerPrimes_iff s q).mp h).2.2 hQ_le_s1
      have hdL_layer_s : dL.layerPrimes s = d.layerPrimes s := by
        rw [hdL_layer s, List.erase_of_not_mem hq_not_s]
      have hU_le_L : U ≤ L := d.subProd_le_of_forall (fun p hp => by
        have hp_ne_q : p ≠ q := fun h => hq_not_s (h ▸ hp)
        have hp_er : p ∈ d.primes.erase q :=
          (List.mem_erase_of_ne hp_ne_q).mpr ((d.mem_layerPrimes_iff s p).mp hp).1
        exact (hdL_sylow p hp_er).1)
      have hD_le_L : D ≤ L := hD_le.trans hU_le_L
      let DL : Subgroup L := D.subgroupOf L
      have hDL_le : DL ≤ dL.subProd (dL.layerPrimes s) := by
        rw [hdL_layer_s]
        have hmap_eq : (dL.subProd (d.layerPrimes s)).map L.subtype = U := by
          have aux : ∀ l : List ℕ, (∀ p ∈ l, p ∈ d.primes.erase q) →
              (dL.subProd l).map L.subtype = d.subProd l := by
            intro l hl
            induction l with
            | nil => simp [SRData.subProd]
            | cons a t iht =>
              change (dL.sylow a ⊔ dL.subProd t).map L.subtype = d.sylow a ⊔ d.subProd t
              have ha := hl a List.mem_cons_self
              rw [Subgroup.map_sup, (hdL_sylow a ha).2, Subgroup.map_subgroupOf_eq_of_le (hdL_sylow a ha).1,
                iht (fun r hr => hl r (List.mem_cons_of_mem a hr))]
          exact aux (d.layerPrimes s) (fun p hp =>
            (List.mem_erase_of_ne (fun h : p = q => hq_not_s (h ▸ hp))).mpr ((d.mem_layerPrimes_iff s p).mp hp).1)
        intro x hx
        have hxU : (x : G) ∈ U := hD_le hx
        rw [← hmap_eq] at hxU
        rcases hxU with ⟨y, hy, hyx⟩
        exact (Subtype.ext hyx) ▸ hy
      have hnc_rel : ∀ p ∈ d.layerPrimes s,
          (d.sylow p ≤ Subgroup.centralizer (d.sylow q : Set G) →
            nonCentralCount dL s p = nonCentralCount d s p) ∧
          (¬ d.sylow p ≤ Subgroup.centralizer (d.sylow q : Set G) →
            nonCentralCount dL s p + 1 = nonCentralCount d s p) := by
        intro p hp
        have hp_ne_q : p ≠ q := fun h => hq_not_s (h ▸ hp)
        have hp_er : p ∈ d.primes.erase q :=
          (List.mem_erase_of_ne hp_ne_q).mpr ((d.mem_layerPrimes_iff s p).mp hp).1
        have hcent_iff : ∀ r ∈ d.primes.erase q,
            dL.sylow p ≤ Subgroup.centralizer (dL.sylow r : Set L) ↔
            d.sylow p ≤ Subgroup.centralizer (d.sylow r : Set G) := by
          intro r hr
          rw [(hdL_sylow p hp_er).2, (hdL_sylow r hr).2]
          constructor
          · intro h x hx y hy
            have hxL : x ∈ L := (hdL_sylow p hp_er).1 hx
            have hyL : y ∈ L := (hdL_sylow r hr).1 hy
            have h1 := h (x := ⟨x, hxL⟩) hx ⟨y, hyL⟩ hy
            exact congrArg Subtype.val h1
          · intro h x hx y hy
            apply Subtype.ext
            exact h hx y.1 hy
        have hfilt_eq : dL.primes.filter (fun r => decide (dL.sylow r ≤ derivedSeries L (s + 1) ∧
              ¬ dL.sylow p ≤ Subgroup.centralizer (dL.sylow r : Set L))) =
            (d.primes.filter (fun r => decide (d.sylow r ≤ derivedSeries G (s + 1) ∧
              ¬ d.sylow p ≤ Subgroup.centralizer (d.sylow r : Set G)))).erase q := by
          rw [hdL_primes]
          have aux : ∀ xs : List ℕ, xs.Nodup → (∀ r ∈ xs, r ∈ d.primes) →
              (xs.erase q).filter (fun r => decide (dL.sylow r ≤ derivedSeries L (s + 1) ∧
                ¬ dL.sylow p ≤ Subgroup.centralizer (dL.sylow r : Set L))) =
              (xs.filter (fun r => decide (d.sylow r ≤ derivedSeries G (s + 1) ∧
                ¬ d.sylow p ≤ Subgroup.centralizer (d.sylow r : Set G)))).erase q := by
            intro xs hnod hsub
            induction xs with
            | nil => simp
            | cons a t iht =>
              have ha_not_t : a ∉ t := (List.nodup_cons.mp hnod).1
              have htnod : t.Nodup := (List.nodup_cons.mp hnod).2
              have htsub : ∀ r ∈ t, r ∈ d.primes := fun r hr => hsub r (List.mem_cons_of_mem a hr)
              by_cases haq : a = q
              · subst a
                simp only [List.erase_cons_head, List.filter_cons]
                have hq_not_tf : q ∉ t.filter (fun r => decide (d.sylow r ≤ derivedSeries G (s + 1) ∧
                    ¬ d.sylow p ≤ Subgroup.centralizer (d.sylow r : Set G))) :=
                  fun h => ha_not_t (List.mem_filter.mp h).1
                have h_erase_t : t.erase q = t := List.erase_of_not_mem ha_not_t
                have hih := iht htnod htsub
                rw [h_erase_t, List.erase_of_not_mem hq_not_tf] at hih
                rw [hih]
                by_cases hc : decide (d.sylow q ≤ derivedSeries G (s + 1) ∧
                    ¬ d.sylow p ≤ Subgroup.centralizer (d.sylow q : Set G)) = true
                · simp only [hc, ↓reduceIte, List.erase_cons_head]
                · simp only [hc, Bool.false_eq_true, ↓reduceIte, List.erase_of_not_mem hq_not_tf]
              · have hne : (a == q) = false := beq_false_of_ne haq
                have ha_er : a ∈ d.primes.erase q := (List.mem_erase_of_ne haq).mpr (hsub a List.mem_cons_self)
                have hcond_eq : decide (dL.sylow a ≤ derivedSeries L (s + 1) ∧
                    ¬ dL.sylow p ≤ Subgroup.centralizer (dL.sylow a : Set L)) =
                    decide (d.sylow a ≤ derivedSeries G (s + 1) ∧
                    ¬ d.sylow p ≤ Subgroup.centralizer (d.sylow a : Set G)) := by
                  simp only [hdL_ds_iff (s + 1) a ha_er, hcent_iff a ha_er]
                simp only [List.erase_cons, hne, Bool.false_eq_true, ↓reduceIte, List.filter_cons, hcond_eq]
                by_cases hc : decide (d.sylow a ≤ derivedSeries G (s + 1) ∧
                    ¬ d.sylow p ≤ Subgroup.centralizer (d.sylow a : Set G)) = true
                · simp only [hc, ↓reduceIte, List.erase_cons, hne, Bool.false_eq_true]
                  exact congrArg (a :: ·) (iht htnod htsub)
                · simp only [hc, Bool.false_eq_true, ↓reduceIte]
                  exact iht htnod htsub
          exact aux d.primes d.nodup (fun _ h => h)
        let Flist := d.primes.filter (fun r => decide (d.sylow r ≤ derivedSeries G (s + 1) ∧
          ¬ d.sylow p ≤ Subgroup.centralizer (d.sylow r : Set G)))
        constructor
        · intro hcent
          have hq_not : q ∉ Flist := by
            simp only [Flist, List.mem_filter, decide_eq_true_eq]
            rintro ⟨_, _, hnc⟩; exact hnc hcent
          change (dL.primes.filter _).length = Flist.length
          rw [hfilt_eq, List.erase_of_not_mem hq_not]
        · intro hnc
          have hq_in : q ∈ Flist := List.mem_filter.mpr ⟨hq_mem, decide_eq_true ⟨hQ_le_s1, hnc⟩⟩
          change (dL.primes.filter _).length + 1 = Flist.length
          rw [hfilt_eq]
          change (Flist.erase q).length + 1 = Flist.length
          have hlen := List.length_erase_of_mem hq_in
          have hpos : 0 < Flist.length := List.length_pos_of_mem hq_in
          omega
      have hDL_card : ∀ p ∈ dL.layerPrimes s,
          p ^ (nonCentralCount dL s p + 1) ≤ Nat.card ↥(DL ⊓ dL.sylow p) := by
        intro p hpL
        have hp : p ∈ d.layerPrimes s := hdL_layer_s ▸ hpL
        have hp_ne_q : p ≠ q := fun h => hq_not_s (h ▸ hp)
        have hp_er : p ∈ d.primes.erase q :=
          (List.mem_erase_of_ne hp_ne_q).mpr ((d.mem_layerPrimes_iff s p).mp hp).1
        have hcard_eq : Nat.card ↥(DL ⊓ dL.sylow p) = Nat.card ↥(D ⊓ d.sylow p) := by
          rw [(hdL_sylow p hp_er).2]
          have h1 : DL ⊓ (d.sylow p).subgroupOf L = (D ⊓ d.sylow p).subgroupOf L := rfl
          rw [h1]
          have hle : D ⊓ d.sylow p ≤ L := inf_le_left.trans hD_le_L
          have hmap := Subgroup.map_subgroupOf_eq_of_le hle
          conv_rhs => rw [← hmap]
          exact Nat.card_congr (((D ⊓ d.sylow p).subgroupOf L).equivMapOfInjective L.subtype Subtype.val_injective).toEquiv
        rw [hcard_eq]
        have hnc_le : nonCentralCount dL s p ≤ nonCentralCount d s p := by
          by_cases hc : d.sylow p ≤ Subgroup.centralizer (d.sylow q : Set G)
          · exact le_of_eq ((hnc_rel p hp).1 hc)
          · have := (hnc_rel p hp).2 hc; omega
        exact (Nat.pow_le_pow_right (d.elem p ((d.mem_layerPrimes_iff s p).mp hp).1).1.pos
          (Nat.add_le_add_right hnc_le 1)).trans (hD_card p hp)
      have hq_pf_s1 : q ∈ (Nat.card (derivedSeries G (s + 1))).primeFactors := by
        rw [d.normal_primeFactors_eq (derivedSeries G (s + 1))]
        exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hq_mem, decide_eq_true hQ_le_s1⟩)
      have hNL_lt : (Nat.card (derivedSeries L (s + 1))).primeFactors.card < N := by
        rw [hdL_pf (s + 1), Finset.card_erase_of_mem hq_pf_s1, hN]
        have hpos : 0 < N := Nat.pos_of_ne_zero hN0
        omega
      obtain ⟨E0', H0', hE0'_le, hH0'_le_ds, hH0'_cent, hE0'_card, ⟨dH0'⟩, hH0'_pf⟩ :=
        ih _ hNL_lt L dL s DL rfl hDL_le hDL_card
      let E₀ : Subgroup G := E0'.map L.subtype
      let H₀ : Subgroup G := H0'.map L.subtype
      have hE0_le_D : E₀ ≤ D := by rintro _ ⟨x, hx, rfl⟩; exact hE0'_le hx
      have hH0_le_L : H₀ ≤ L := by rintro _ ⟨x, _, rfl⟩; exact x.2
      have hH0_le_ds : H₀ ≤ derivedSeries G s := by
        rintro _ ⟨x, hx, rfl⟩
        exact map_derivedSeries_le L.subtype s ⟨x, hH0'_le_ds hx, rfl⟩
      have hH0_cent_E0 : H₀ ≤ Subgroup.centralizer (E₀ : Set G) := by
        rintro _ ⟨h, hh, rfl⟩ _ ⟨e, he, rfl⟩
        exact congrArg Subtype.val (hH0'_cent hh e he)
      let eH0 : H0' ≃* H₀ := H0'.equivMapOfInjective L.subtype Subtype.val_injective
      have hH0_ds_pf : ∀ i : ℕ, (Nat.card (derivedSeries H₀ i)).primeFactors =
          (Nat.card (derivedSeries L (s + i))).primeFactors := by
        intro i
        rw [← derivedSeries_card_congr eH0 i, hH0'_pf i]
      obtain ⟨m', hm'⟩ : ∃ m', K = s + m' + 1 := ⟨K - s - 1, by omega⟩
      let A : Subgroup G := (derivedSeries H₀ m').map H₀.subtype
      have hA_le_H0 : A ≤ H₀ := by rintro _ ⟨x, _, rfl⟩; exact x.2
      have hA_le_L : A ≤ L := hA_le_H0.trans hH0_le_L
      have hA_cop_q : Nat.Coprime (Nat.card A) q := by
        have hcop_LQ : Nat.Coprime (Nat.card L) q := by
          have hLpf : (Nat.card L).primeFactors = (d.primes.erase q).toFinset := by
            rw [dL.primeFactors_eq, hdL_primes]
          have hq_not_L : ¬ q ∣ Nat.card L := by
            intro hdvd
            have hmem : q ∈ (Nat.card L).primeFactors :=
              Nat.mem_primeFactors.mpr ⟨hq_pr, hdvd, Nat.card_pos.ne'⟩
            rw [hLpf, List.mem_toFinset] at hmem
            exact List.Nodup.not_mem_erase d.nodup hmem
          exact (hq_pr.coprime_iff_not_dvd.mpr hq_not_L).symm
        exact hcop_LQ.coprime_dvd_left (Subgroup.card_dvd_of_le hA_le_L)
      have hA_norm_Q : A ≤ normSub (d.sylow q) := fun g _ => by
        rw [Subgroup.mem_normalizer_iff]
        intro x
        exact ⟨fun hx => hQ_norm.conj_mem x hx g,
          fun hgx => by simpa [mul_assoc] using hQ_norm.conj_mem (g * x * g⁻¹) hgx g⁻¹⟩
      let Q₁ : Subgroup G := ⁅d.sylow q, A⁆
      have hQ1_le_Q : Q₁ ≤ d.sylow q := by
        rw [Subgroup.commutator_le]
        intro x hx a ha
        have hax : a * x⁻¹ * a⁻¹ ∈ d.sylow q := hQ_norm.conj_mem x⁻¹ ((d.sylow q).inv_mem hx) a
        have : ⁅x, a⁆ = x * (a * x⁻¹ * a⁻¹) := by simp [commutatorElement_def, mul_assoc]
        rw [this]; exact (d.sylow q).mul_mem hx hax
      have hQ1_ne : Q₁ ≠ ⊥ := by
        have hq_layerK' : q ∈ d.layerPrimes ((s + m') + 1) := hm' ▸ hq_layerK
        obtain ⟨ir, iq', hir, hiq', hir_lt, hiq'_eq, hr_layer, hr_faith⟩ :=
          d.exists_faithful_prev_layer hq_layerK'
        set r := d.primes[ir]
        have hr_mem : r ∈ d.primes := List.getElem_mem hir
        have hr_pr : r.Prime := (d.elem r hr_mem).1
        have hr_ne_q : r ≠ q := fun h => absurd ((d.nodup.getElem_inj_iff).mp (h.trans hiq'_eq.symm)) (by omega)
        have hr_pf_G : r ∈ (Nat.card (derivedSeries G (s + m'))).primeFactors := by
          rw [d.normal_primeFactors_eq (derivedSeries G (s + m'))]
          exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hr_mem, decide_eq_true ((d.mem_layerPrimes_iff _ _).mp hr_layer).2.1⟩)
        have hr_pf_A : r ∈ (Nat.card A).primeFactors := by
          have hA_card : Nat.card A = Nat.card (derivedSeries H₀ m') :=
            (Nat.card_congr ((derivedSeries H₀ m').equivMapOfInjective H₀.subtype Subtype.val_injective).toEquiv).symm
          rw [hA_card, hH0_ds_pf m', hdL_pf (s + m')]
          exact Finset.mem_erase.mpr ⟨hr_ne_q, hr_pf_G⟩
        have hr_dvd_A : r ∣ Nat.card A := (Nat.mem_primeFactors.mp hr_pf_A).2.1
        obtain ⟨⟨a, haA⟩, ha_ord_sub⟩ := exists_elem_order_prime (G := A) hr_pr hr_dvd_A
        have ha_ord : orderOf a = r := (Subgroup.orderOf_coe (⟨a, haA⟩ : A)).trans ha_ord_sub
        let _ : Fact r.Prime := ⟨hr_pr⟩
        have hR_card : Nat.card (d.sylow r) = r ^ (Nat.card G).factorization r := by
          have hcop_rest : Nat.Coprime (Nat.card (d.sylow r))
              ((d.primes.erase r).map (fun t => Nat.card (d.sylow t))).prod := by
            refine Nat.coprime_list_prod_right_iff.mpr ?_
            intro y hy; rcases List.mem_map.mp hy with ⟨t, ht, rfl⟩
            exact (d.elem r hr_mem).coprime_of_ne (d.elem t (List.mem_of_mem_erase ht))
              (fun h => List.Nodup.not_mem_erase d.nodup (h ▸ ht))
          have hprod : Nat.card G = Nat.card (d.sylow r) *
              ((d.primes.erase r).map (fun t => Nat.card (d.sylow t))).prod := by
            rw [d.card_eq]
            have hperm := List.perm_cons_erase hr_mem
            simpa using (hperm.map (fun t => Nat.card (d.sylow t))).prod_eq
          obtain ⟨e_r, _, hRc⟩ := (d.elem r hr_mem).card_eq_pow
          have hnot_dvd : ¬ r ∣ ((d.primes.erase r).map (fun t => Nat.card (d.sylow t))).prod := by
            intro hdvd
            have h1 : r ∣ Nat.card (d.sylow r) := by
              rw [hRc]; exact dvd_pow_self r (by omega)
            exact hr_pr.not_dvd_one (hcop_rest.gcd_eq_one ▸ Nat.dvd_gcd h1 hdvd)
          have hpos_rest : ((d.primes.erase r).map (fun t => Nat.card (d.sylow t))).prod ≠ 0 := by
            refine List.prod_ne_zero (fun h0 => ?_)
            rcases List.mem_map.mp h0 with ⟨t, _, ht0⟩; exact Nat.card_pos.ne' ht0
          have hfact : (Nat.card G).factorization r = e_r := by
            rw [hprod, Nat.factorization_mul Nat.card_pos.ne' hpos_rest, Finsupp.add_apply,
              hRc, hr_pr.factorization_pow, Finsupp.single_eq_same,
              Nat.factorization_eq_zero_of_not_dvd hnot_dvd, add_zero]
          rw [hfact, hRc]
        obtain ⟨SR, hR_le_SR⟩ := (d.elem r hr_mem).isPGroup.exists_le_sylow
        have hSR_eq : (SR : Subgroup G) = d.sylow r := by
          apply (Subgroup.eq_of_le_of_card_ge hR_le_SR ?_).symm
          rw [hR_card, SR.card_eq_multiplicity]
        have ha_pg : IsPGroup r (Subgroup.zpowers a) := by
          rw [IsPGroup.iff_card]; exact ⟨1, by rw [Nat.card_zpowers, ha_ord, pow_one]⟩
        obtain ⟨Sa, ha_le_Sa⟩ := ha_pg.exists_le_sylow
        obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G Sa SR
        have hgag : g * a * g⁻¹ ∈ d.sylow r := by
          have hx_in : g * a * g⁻¹ ∈ ((g • Sa : Sylow r G) : Set G) := by
            rw [Sylow.coe_smul]; exact ⟨a, ha_le_Sa (Subgroup.mem_zpowers a), rfl⟩
          rw [hg] at hx_in
          exact hSR_eq ▸ hx_in
        intro hbot
        have ha_cent : a ∈ Subgroup.centralizer (d.sylow q : Set G) := by
          intro x hx
          have h1 : ⁅x, a⁆ ∈ Q₁ := Subgroup.commutator_mem_commutator hx haA
          rw [hbot, Subgroup.mem_bot] at h1
          exact commutatorElement_eq_one_iff_mul_comm.mp h1
        have hgag_cent : g * a * g⁻¹ ∈ Subgroup.centralizer (d.sylow q : Set G) := by
          intro x hx
          have hx' : g⁻¹ * x * g ∈ d.sylow q := by
            simpa [inv_inv] using hQ_norm.conj_mem x hx g⁻¹
          have hc := ha_cent (g⁻¹ * x * g) hx'
          calc x * (g * a * g⁻¹) = g * ((g⁻¹ * x * g) * a) * g⁻¹ := by group
            _ = g * (a * (g⁻¹ * x * g)) * g⁻¹ := by rw [hc]
            _ = (g * a * g⁻¹) * x := by group
        have hgag1 : g * a * g⁻¹ = 1 := by
          have : g * a * g⁻¹ ∈ d.sylow r ⊓ Subgroup.centralizer (d.sylow q : Set G) := ⟨hgag, hgag_cent⟩
          rwa [hr_faith, Subgroup.mem_bot] at this
        have ha1 : a = 1 := by
          calc a = g⁻¹ * (g * a * g⁻¹) * g := by group
            _ = g⁻¹ * 1 * g := by rw [hgag1]
            _ = 1 := by group
        rw [ha1, orderOf_one] at ha_ord
        exact hr_pr.ne_one ha_ord.symm
      have hEH_norm_A : E₀ ⊔ H₀ ≤ normSub A := by
        refine sup_le ?_ ?_
        · intro e he
          rw [Subgroup.mem_normalizer_iff]
          intro x
          have hcomm : ∀ y ∈ A, e * y * e⁻¹ = y := fun y hy => by
            rw [hH0_cent_E0 (hA_le_H0 hy) e he, mul_inv_cancel_right]
          constructor
          · intro hx; rw [hcomm x hx]; exact hx
          · intro hex
            have : e⁻¹ * (e * x * e⁻¹) * e = x := by group
            rw [← this]
            have hc := hH0_cent_E0 (hA_le_H0 hex) e⁻¹ (E₀.inv_mem he)
            rwa [hc, inv_mul_cancel_right]
        · intro h hh
          rw [Subgroup.mem_normalizer_iff]
          have hds_norm : (derivedSeries H₀ m').Normal := inferInstance
          intro x
          constructor
          · rintro ⟨a, ha, rfl⟩
            exact ⟨⟨h, hh⟩ * a * ⟨h, hh⟩⁻¹, hds_norm.conj_mem a ha ⟨h, hh⟩, rfl⟩
          · rintro ⟨a, ha, hax⟩
            have hxH0 : x ∈ H₀ := by
              have : x = h⁻¹ * (h * x * h⁻¹) * h := by group
              rw [this]; exact H₀.mul_mem (H₀.mul_mem (H₀.inv_mem hh) (hax ▸ a.2)) hh
            have ha_eq : a = ⟨h, hh⟩ * ⟨x, hxH0⟩ * ⟨h, hh⟩⁻¹ := Subtype.ext hax
            rw [ha_eq] at ha
            have hxA : ⟨x, hxH0⟩ ∈ derivedSeries H₀ m' := by
              have hconj := hds_norm.conj_mem _ ha ⟨h, hh⟩⁻¹
              have heq : ⟨h, hh⟩⁻¹ * (⟨h, hh⟩ * ⟨x, hxH0⟩ * ⟨h, hh⟩⁻¹) * ⟨h, hh⟩⁻¹⁻¹ = (⟨x, hxH0⟩ : H₀) := by group
              exact heq ▸ hconj
            exact ⟨⟨x, hxH0⟩, hxA, rfl⟩
      have hEH_norm_Q1 : E₀ ⊔ H₀ ≤ normSub Q₁ := by
        intro g hg
        rw [Subgroup.mem_normalizer_iff]
        have hconj : ∀ w ∈ E₀ ⊔ H₀, Q₁ ≤ Q₁.comap (MulAut.conj w).toMonoidHom := by
          intro w hw
          rw [Subgroup.commutator_le]
          intro x hx a ha
          show w * ⁅x, a⁆ * w⁻¹ ∈ Q₁
          have h1 : w * ⁅x, a⁆ * w⁻¹ = ⁅w * x * w⁻¹, w * a * w⁻¹⁆ := by
            simp [commutatorElement_def]; group
          rw [h1]
          exact Subgroup.commutator_mem_commutator (hQ_norm.conj_mem x hx w)
            ((Subgroup.mem_normalizer_iff.mp (hEH_norm_A hw) a).mp ha)
        intro x
        exact ⟨fun hx => hconj g hg hx,
          fun hgx => by simpa [MulAut.conj_apply, mul_assoc] using hconj g⁻¹ ((E₀ ⊔ H₀).inv_mem hg) hgx⟩
      let _ : Fintype G := Fintype.ofFinite G
      let S2 : Finset (Subgroup G) :=
        Finset.univ.filter (fun K => K ≤ Q₁ ∧ E₀ ⊔ H₀ ≤ normSub K ∧ K ≠ ⊥)
      have hS2_ne : S2.Nonempty := ⟨Q₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hEH_norm_Q1, hQ1_ne⟩⟩
      obtain ⟨Q₂, hQ2_mem, hQ2_min⟩ := Finset.exists_min_image S2 (fun K => Nat.card K) hS2_ne
      have hQ2_spec := (Finset.mem_filter.mp hQ2_mem).2
      have hQ2_le_Q1 : Q₂ ≤ Q₁ := hQ2_spec.1
      have hQ2_le_Q : Q₂ ≤ d.sylow q := hQ2_le_Q1.trans hQ1_le_Q
      have hEH_norm_Q2 : E₀ ⊔ H₀ ≤ normSub Q₂ := hQ2_spec.2.1
      have hQ2_ne : Q₂ ≠ ⊥ := hQ2_spec.2.2
      have hQ2_irred : ∀ K ≤ Q₂, E₀ ⊔ H₀ ≤ normSub K → K = ⊥ ∨ K = Q₂ := by
        intro K hKQ2 hKnorm
        by_cases hKbot : K = ⊥
        · exact Or.inl hKbot
        · right
          have hK_mem : K ∈ S2 := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hKQ2.trans hQ2_le_Q1, hKnorm, hKbot⟩
          exact Subgroup.eq_of_le_of_card_ge hKQ2 (hQ2_min K hK_mem)
      have hQ2_el : IsElemAbelian q Q₂ :=
        ⟨hq_pr, fun x hx y hy => (d.elem q hq_mem).2.1 x (hQ2_le_Q hx) y (hQ2_le_Q hy),
          fun x hx => (d.elem q hq_mem).2.2.1 x (hQ2_le_Q hx), hQ2_ne⟩
      let E : Subgroup G := E₀ ⊓ Subgroup.centralizer (Q₂ : Set G)
      have hE_le_D : E ≤ D := inf_le_left.trans hE0_le_D
      have hE0_cent_EH : E₀ ≤ Subgroup.centralizer ((E₀ ⊔ H₀ : Subgroup G) : Set G) := by
        intro e he
        have hle : E₀ ⊔ H₀ ≤ Subgroup.centralizer {e} := by
          refine sup_le ?_ ?_
          · intro x hx z hz; rw [Set.mem_singleton_iff.mp hz]
            exact hU_ab e (hD_le (hE0_le_D he)) x (hD_le (hE0_le_D hx))
          · intro x hx z hz; rw [Set.mem_singleton_iff.mp hz]
            exact hH0_cent_E0 hx e he
        intro x hx
        exact (hle hx e (Set.mem_singleton e)).symm
      have hE_card_bound : ∀ p ∈ d.layerPrimes s,
          Nat.card ↥(D ⊓ d.sylow p) ≤ Nat.card ↥(E ⊓ d.sylow p) * p ^ nonCentralCount d s p := by
        intro p hp
        have hp_mem : p ∈ d.primes := ((d.mem_layerPrimes_iff s p).mp hp).1
        have hp_ne_q : p ≠ q := fun h => hq_not_s (h ▸ hp)
        have hp_er : p ∈ d.primes.erase q := (List.mem_erase_of_ne hp_ne_q).mpr hp_mem
        have hE0_p_eq : Nat.card ↥(E₀ ⊓ d.sylow p) = Nat.card ↥(E0' ⊓ dL.sylow p) := by
          rw [(hdL_sylow p hp_er).2]
          have hmap : (E0' ⊓ (d.sylow p).subgroupOf L).map L.subtype = E₀ ⊓ d.sylow p := by
            ext x
            simp only [Subgroup.mem_map, Subgroup.mem_inf, Subgroup.mem_subgroupOf, E₀]
            constructor
            · rintro ⟨a, ⟨ha1, ha2⟩, rfl⟩; exact ⟨⟨a, ha1, rfl⟩, ha2⟩
            · rintro ⟨⟨a, ha1, rfl⟩, ha2⟩; exact ⟨a, ⟨ha1, ha2⟩, rfl⟩
          rw [← hmap]
          exact (Nat.card_congr ((E0' ⊓ (d.sylow p).subgroupOf L).equivMapOfInjective L.subtype Subtype.val_injective).toEquiv).symm
        have hD_p_eq : Nat.card ↥(D ⊓ d.sylow p) = Nat.card ↥(DL ⊓ dL.sylow p) := by
          rw [(hdL_sylow p hp_er).2]
          have h1 : DL ⊓ (d.sylow p).subgroupOf L = (D ⊓ d.sylow p).subgroupOf L := rfl
          rw [h1]
          have hmap : ((D ⊓ d.sylow p).subgroupOf L).map L.subtype = D ⊓ d.sylow p :=
            Subgroup.map_subgroupOf_eq_of_le (inf_le_left.trans hD_le_L)
          conv_lhs => rw [← hmap]
          exact (Nat.card_congr (((D ⊓ d.sylow p).subgroupOf L).equivMapOfInjective L.subtype Subtype.val_injective).toEquiv).symm
        have hIH_p : Nat.card ↥(D ⊓ d.sylow p) ≤ Nat.card ↥(E₀ ⊓ d.sylow p) * p ^ nonCentralCount dL s p := by
          rw [hD_p_eq, hE0_p_eq]
          exact hE0'_card p (hdL_layer_s.symm ▸ hp)
        by_cases hcent : d.sylow p ≤ Subgroup.centralizer (d.sylow q : Set G)
        · have hnc_eq : nonCentralCount dL s p = nonCentralCount d s p := (hnc_rel p hp).1 hcent
          have hEP_eq : E ⊓ d.sylow p = E₀ ⊓ d.sylow p := by
            ext x
            simp only [Subgroup.mem_inf, E]
            constructor
            · rintro ⟨⟨hxE0, _⟩, hxP⟩; exact ⟨hxE0, hxP⟩
            · rintro ⟨hxE0, hxP⟩
              exact ⟨⟨hxE0, fun y hy => hcent hxP y (hQ2_le_Q hy)⟩, hxP⟩
          rw [hEP_eq, ← hnc_eq]
          exact hIH_p
        · have hnc_succ : nonCentralCount dL s p + 1 = nonCentralCount d s p := (hnc_rel p hp).2 hcent
          have hschur := central_elemAbelian_index_le_prime (d.elem p hp_mem) hQ2_el hEH_norm_Q2
            hQ2_irred le_sup_left hE0_cent_EH
          have hE_eq : E₀ ⊓ d.sylow p ⊓ Subgroup.centralizer (Q₂ : Set G) = E ⊓ d.sylow p := by
            ext x; simp [E, and_assoc, and_comm]
          rw [hE_eq] at hschur
          rw [← hnc_succ, pow_succ]
          calc Nat.card ↥(D ⊓ d.sylow p)
              ≤ Nat.card ↥(E₀ ⊓ d.sylow p) * p ^ nonCentralCount dL s p := hIH_p
            _ ≤ (Nat.card ↥(E ⊓ d.sylow p) * p) * p ^ nonCentralCount dL s p :=
                Nat.mul_le_mul_right _ hschur
            _ = Nat.card ↥(E ⊓ d.sylow p) * (p ^ nonCentralCount dL s p * p) := by ring
      let S3 : Finset (Subgroup G) :=
        Finset.univ.filter (fun K => K ≤ Q₂ ∧ H₀ ≤ normSub K ∧ K ≠ ⊥)
      have hH0_norm_Q2 : H₀ ≤ normSub Q₂ := le_sup_right.trans hEH_norm_Q2
      have hS3_ne : S3.Nonempty := ⟨Q₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hH0_norm_Q2, hQ2_ne⟩⟩
      obtain ⟨Q₃, hQ3_mem, hQ3_min⟩ := Finset.exists_min_image S3 (fun K => Nat.card K) hS3_ne
      have hQ3_spec := (Finset.mem_filter.mp hQ3_mem).2
      have hQ3_le_Q2 : Q₃ ≤ Q₂ := hQ3_spec.1
      have hQ3_le_Q1 : Q₃ ≤ Q₁ := hQ3_le_Q2.trans hQ2_le_Q1
      have hQ3_le_Q : Q₃ ≤ d.sylow q := hQ3_le_Q1.trans hQ1_le_Q
      have hH0_norm_Q3 : H₀ ≤ normSub Q₃ := hQ3_spec.2.1
      have hQ3_ne : Q₃ ≠ ⊥ := hQ3_spec.2.2
      have hQ3_irred : ∀ K ≤ Q₃, H₀ ≤ normSub K → K = ⊥ ∨ K = Q₃ := by
        intro K hKQ3 hKnorm
        by_cases hKbot : K = ⊥
        · exact Or.inl hKbot
        · right
          have hK_mem : K ∈ S3 := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hKQ3.trans hQ3_le_Q2, hKnorm, hKbot⟩
          exact Subgroup.eq_of_le_of_card_ge hKQ3 (hQ3_min K hK_mem)
      have hQ3_el : IsElemAbelian q Q₃ :=
        ⟨hq_pr, fun x hx y hy => (d.elem q hq_mem).2.1 x (hQ3_le_Q hx) y (hQ3_le_Q hy),
          fun x hx => (d.elem q hq_mem).2.2.1 x (hQ3_le_Q hx), hQ3_ne⟩
      let H : Subgroup G := H₀ ⊔ Q₃
      have hH_le_ds : H ≤ derivedSeries G s :=
        sup_le hH0_le_ds (hQ3_le_Q.trans (hQ_le_K.trans (derivedSeries_antitone G (by omega))))
      have hH_cent_E : H ≤ Subgroup.centralizer (E : Set G) := by
        refine sup_le ?_ ?_
        · intro h hh e he; exact hH0_cent_E0 hh e he.1
        · intro x hx e he; exact (he.2 x (hQ3_le_Q2 hx)).symm
      have hH0_cop_Q3 : Nat.Coprime (Nat.card H₀) (Nat.card Q₃) := by
        have hH0_dvd : Nat.card H₀ ∣ Nat.card L := Subgroup.card_dvd_of_le hH0_le_L
        have hQ3_dvd : Nat.card Q₃ ∣ Nat.card (d.sylow q) := Subgroup.card_dvd_of_le hQ3_le_Q
        have hcop_LQ : Nat.Coprime (Nat.card L) (Nat.card (d.sylow q)) := by
          obtain ⟨a, _, hQa⟩ := (d.elem q hq_mem).card_eq_pow
          rw [hQa]
          refine Nat.Coprime.pow_right a ?_
          have hLpf : (Nat.card L).primeFactors = (d.primes.erase q).toFinset := by
            rw [dL.primeFactors_eq, hdL_primes]
          have hq_not_L : ¬ q ∣ Nat.card L := by
            intro hdvd
            have hmem : q ∈ (Nat.card L).primeFactors :=
              Nat.mem_primeFactors.mpr ⟨hq_pr, hdvd, Nat.card_pos.ne'⟩
            rw [hLpf, List.mem_toFinset] at hmem
            exact List.Nodup.not_mem_erase d.nodup hmem
          exact (hq_pr.coprime_iff_not_dvd.mpr hq_not_L).symm
        exact (hcop_LQ.coprime_dvd_left hH0_dvd).coprime_dvd_right hQ3_dvd
      have hH_card : Nat.card H = Nat.card H₀ * Nat.card Q₃ :=
        card_sup_of_normalizes_coprime hH0_norm_Q3 hH0_cop_Q3
      have hH0_inf_Q3 : H₀ ⊓ Q₃ = ⊥ := by
        rw [eq_bot_iff]
        intro x ⟨hxH0, hxQ3⟩
        have : x ∈ L ⊓ d.sylow q := ⟨hH0_le_L hxH0, hQ3_le_Q hxQ3⟩
        rwa [hLQ_bot] at this
      have hq_not_H0' : q ∉ dH0'.primes := by
        intro hmem
        have h1 : q ∈ (Nat.card H0').primeFactors := by
          rw [dH0'.primeFactors_eq]; exact List.mem_toFinset.mpr hmem
        have h2 : q ∈ (Nat.card (derivedSeries L (s + 0))).primeFactors := by
          rw [← hH0'_pf 0, derivedSeries_zero, Subgroup.card_top]; exact h1
        rw [hdL_pf (s + 0)] at h2
        exact (Finset.mem_erase.mp h2).1 rfl
      let emb : H0' →* H :=
        { toFun := fun x => ⟨x.1.1, Subgroup.mem_sup_left ⟨x.1, x.2, rfl⟩⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl }
      have hemb_inj : Function.Injective emb := fun a b hab =>
        Subtype.ext (Subtype.ext (congrArg (fun z : H => z.1) hab))
      let Q3' : Subgroup H := Q₃.subgroupOf H
      have hQ3'_card : Nat.card Q3' = Nat.card Q₃ := by
        have hmap := Subgroup.map_subgroupOf_eq_of_le (le_sup_right : Q₃ ≤ H)
        rw [← hmap]
        exact Nat.card_congr (Q3'.equivMapOfInjective H.subtype Subtype.val_injective).toEquiv
      have hH0_card_eq : Nat.card H₀ = Nat.card H0' :=
        (Nat.card_congr eH0.toEquiv).symm
      let syl : ℕ → Subgroup H := fun r => if r = q then Q3' else (dH0'.sylow r).map emb
      have hsyl_ne : ∀ r, r ≠ q → syl r = (dH0'.sylow r).map emb := fun r hr => if_neg hr
      have hsyl_q : syl q = Q3' := if_pos rfl
      let dH : SRData H :=
        { primes := dH0'.primes ++ [q]
          nodup := List.nodup_append.mpr ⟨dH0'.nodup, List.nodup_singleton q,
            fun a ha b hb => by simp only [List.mem_singleton] at hb; subst hb; exact fun h => hq_not_H0' (h ▸ ha)⟩
          sylow := syl
          elem := fun r hr => by
            rcases List.mem_append.mp hr with hrH0 | hrq
            · have hne : r ≠ q := fun h => hq_not_H0' (h ▸ hrH0)
              rw [hsyl_ne r hne]
              have hel := dH0'.elem r hrH0
              refine ⟨hel.1,
                by rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; rw [← map_mul, ← map_mul, hel.2.1 a ha b hb],
                by rintro _ ⟨a, ha, rfl⟩; rw [← map_pow, hel.2.2.1 a ha, map_one],
                fun hbot => hel.2.2.2 (eq_bot_iff.mpr fun a ha => by
                  have h1 : emb a ∈ (dH0'.sylow r).map emb := Subgroup.mem_map_of_mem emb ha
                  rw [hbot, Subgroup.mem_bot] at h1
                  exact hemb_inj (h1.trans (map_one emb).symm))⟩
            · simp only [List.mem_singleton] at hrq; subst hrq
              rw [hsyl_q]
              refine ⟨hq_pr,
                fun x hx y hy => Subtype.ext (hQ3_el.2.1 x.1 hx y.1 hy),
                fun x hx => Subtype.ext (by simpa using hQ3_el.2.2.1 x.1 hx),
                fun hbot => hQ3_ne (eq_bot_iff.mpr fun x hx => by
                  have h1 : (⟨x, Subgroup.mem_sup_right hx⟩ : H) ∈ Q3' := hx
                  rw [hbot, Subgroup.mem_bot] at h1
                  exact congrArg Subtype.val h1)⟩
          normalizes := fun {i j} hi hj hij => by
            have hlen : (dH0'.primes ++ [q]).length = dH0'.primes.length + 1 := by simp
            have hi_lt : i < dH0'.primes.length := by omega
            have hpi : (dH0'.primes ++ [q])[i] = dH0'.primes[i] := List.getElem_append_left hi_lt
            have hpi_ne : dH0'.primes[i] ≠ q := fun h => hq_not_H0' (h ▸ List.getElem_mem hi_lt)
            rw [hpi, hsyl_ne _ hpi_ne]
            by_cases hj_last : j = dH0'.primes.length
            · have hpj : (dH0'.primes ++ [q])[j] = q := by simp [hj_last]
              rw [hpj, hsyl_q]
              rintro _ ⟨a, _, rfl⟩
              rw [Subgroup.mem_normalizer_iff]
              intro x
              exact Subgroup.mem_normalizer_iff.mp (hH0_norm_Q3 ⟨a.1, a.2, rfl⟩) x.1
            · have hj_lt : j < dH0'.primes.length := by omega
              have hpj : (dH0'.primes ++ [q])[j] = dH0'.primes[j] := List.getElem_append_left hj_lt
              have hpj_ne : dH0'.primes[j] ≠ q := fun h => hq_not_H0' (h ▸ List.getElem_mem hj_lt)
              rw [hpj, hsyl_ne _ hpj_ne]
              rintro _ ⟨a, ha, rfl⟩
              rw [Subgroup.mem_normalizer_iff]
              intro x
              have hn := Subgroup.mem_normalizer_iff.mp (dH0'.normalizes hi_lt hj_lt hij ha)
              constructor
              · rintro ⟨b, hb, rfl⟩
                exact ⟨a * b * a⁻¹, (hn b).mp hb, by simp [map_mul, map_inv]⟩
              · rintro ⟨b, hb, hbx⟩
                have hconj : x = emb (a⁻¹ * b * a) := by
                  calc x = (emb a)⁻¹ * (emb a * x * (emb a)⁻¹) * emb a := by group
                    _ = (emb a)⁻¹ * emb b * emb a := by rw [← hbx]
                    _ = emb (a⁻¹ * b * a) := by simp [map_mul, map_inv]
                have hb' : a⁻¹ * b * a ∈ dH0'.sylow dH0'.primes[j] :=
                  (hn (a⁻¹ * b * a)).mpr (by simpa [mul_assoc] using hb)
                exact ⟨a⁻¹ * b * a, hb', hconj.symm⟩
          card_eq := by
            rw [hH_card, hH0_card_eq, dH0'.card_eq, List.map_append, List.prod_append,
              List.map_singleton, List.prod_singleton, hsyl_q, hQ3'_card]
            congr 1; congr 1
            apply List.map_congr_left
            intro r hr
            have hne : r ≠ q := fun h => hq_not_H0' (h ▸ hr)
            rw [hsyl_ne r hne]
            exact Nat.card_congr ((dH0'.sylow r).equivMapOfInjective emb hemb_inj).toEquiv
          irred := fun i hi K0 hK0 hK0norm => by
            have hlen : (dH0'.primes ++ [q]).length = dH0'.primes.length + 1 := by simp
            by_cases hi_last : i = dH0'.primes.length
            · have hpi : (dH0'.primes ++ [q])[i] = q := by simp [hi_last]
              rw [hpi, hsyl_q] at hK0 ⊢
              let K_sub : Subgroup G := K0.map H.subtype
              have hK_le_Q3 : K_sub ≤ Q₃ := by rintro _ ⟨x, hx, rfl⟩; exact hK0 hx
              have hH0_norm_K : H₀ ≤ normSub K_sub := by
                have htop_norm : (⊤ : Subgroup H0').map emb ≤ normSub K0 := by
                  rw [← dH0'.subProd_primes_eq_top]
                  rintro _ ⟨x, hx, rfl⟩
                  have hle : dH0'.subProd dH0'.primes ≤ (normSub K0).comap emb := by
                    apply dH0'.subProd_le_of_forall
                    intro r hr
                    obtain ⟨j, hj, hjr⟩ := List.getElem_of_mem hr
                    have hj_ne : r ≠ q := fun h => hq_not_H0' (h ▸ hr)
                    have hj_l : j < (dH0'.primes ++ [q]).length := by omega
                    have hlj : (dH0'.primes ++ [q])[j] = r := by rw [List.getElem_append_left hj, hjr]
                    intro a ha
                    have hmem : emb a ∈ syl (dH0'.primes ++ [q])[j] := by
                      rw [hlj, hsyl_ne r hj_ne]; exact Subgroup.mem_map_of_mem _ ha
                    exact hK0norm j hj_l (by omega) hmem
                  exact hle hx
                rintro _ ⟨x, hx, rfl⟩
                have hmem := Subgroup.mem_normalizer_iff.mp
                  (htop_norm (Subgroup.mem_map_of_mem _ (Subgroup.mem_top (⟨x, hx⟩ : H0'))))
                rw [Subgroup.mem_normalizer_iff]
                intro y
                constructor
                · rintro ⟨z, hz, rfl⟩
                  exact ⟨emb ⟨x, hx⟩ * z * (emb ⟨x, hx⟩)⁻¹, (hmem z).mp hz, rfl⟩
                · rintro ⟨z, hz, hzy⟩
                  have hz' : (emb ⟨x, hx⟩)⁻¹ * z * emb ⟨x, hx⟩ ∈ K0 :=
                    (hmem ((emb ⟨x, hx⟩)⁻¹ * z * emb ⟨x, hx⟩)).mpr (by simpa [mul_assoc] using hz)
                  exact ⟨(emb ⟨x, hx⟩)⁻¹ * z * emb ⟨x, hx⟩, hz', by
                    change x.1⁻¹ * z.1 * x.1 = y
                    have hzy' : z.1 = x.1 * y * x.1⁻¹ := hzy
                    rw [hzy']; group⟩
              rcases hQ3_irred K_sub hK_le_Q3 hH0_norm_K with hbot | htop
              · left; rw [eq_bot_iff]; intro x hx
                have : (x : G) ∈ K_sub := ⟨x, hx, rfl⟩
                rw [hbot, Subgroup.mem_bot] at this; exact Subtype.ext this
              · right; apply le_antisymm hK0; intro x hx
                have hxK : (x : G) ∈ K_sub := htop.symm ▸ hx
                rcases hxK with ⟨z, hz, hzx⟩; exact (Subtype.ext hzx) ▸ hz
            · have hi_lt : i < dH0'.primes.length := by omega
              have hpi : (dH0'.primes ++ [q])[i] = dH0'.primes[i] := List.getElem_append_left hi_lt
              have hpi_ne : dH0'.primes[i] ≠ q := fun h => hq_not_H0' (h ▸ List.getElem_mem hi_lt)
              rw [hpi, hsyl_ne _ hpi_ne] at hK0 ⊢
              let K1 : Subgroup H0' := K0.comap emb
              have hK1le : K1 ≤ dH0'.sylow dH0'.primes[i] := by
                intro x hx; rcases hK0 hx with ⟨y, hy, hyx⟩; exact hemb_inj hyx ▸ hy
              have hK1norm : ∀ (j : ℕ) (hj : j < dH0'.primes.length), j < i →
                  dH0'.sylow dH0'.primes[j] ≤ normSub K1 := by
                intro j hj hji a ha
                have hj_ne : dH0'.primes[j] ≠ q := fun h => hq_not_H0' (h ▸ List.getElem_mem hj)
                have hj_l : j < (dH0'.primes ++ [q]).length := by omega
                have hlj : (dH0'.primes ++ [q])[j] = dH0'.primes[j] := List.getElem_append_left hj
                have ha' : emb a ∈ syl (dH0'.primes ++ [q])[j] := by
                  rw [hlj, hsyl_ne _ hj_ne]; exact Subgroup.mem_map_of_mem _ ha
                rw [Subgroup.mem_normalizer_iff]; intro b
                have hn := Subgroup.mem_normalizer_iff.mp (hK0norm j hj_l hji ha') (emb b)
                have hconj : emb a * emb b * (emb a)⁻¹ = emb (a * b * a⁻¹) := by
                  rw [← map_inv, ← map_mul, ← map_mul]
                rw [hconj] at hn; exact hn
              rcases dH0'.irred i hi_lt K1 hK1le hK1norm with hbot | heq
              · left; rw [eq_bot_iff]; intro x hx
                rcases hK0 hx with ⟨a, _, rfl⟩
                have : a ∈ K1 := hx
                rw [hbot, Subgroup.mem_bot] at this
                rw [this, map_one]; exact Subgroup.one_mem _
              · right; apply le_antisymm hK0
                rintro _ ⟨a, ha, rfl⟩
                exact (show a ∈ K1 from heq.symm ▸ ha) }
      have hQ3'_norm : Q3'.Normal := by
        have hH_norm_Q3 : H ≤ normSub Q₃ := sup_le hH0_norm_Q3 (fun x hx => by
          rw [Subgroup.mem_normalizer_iff]
          intro y
          exact ⟨fun hy => Q₃.mul_mem (Q₃.mul_mem hx hy) (Q₃.inv_mem hx),
            fun hxy => by
              have : y = x⁻¹ * (x * y * x⁻¹) * x := by group
              rw [this]; exact Q₃.mul_mem (Q₃.mul_mem (Q₃.inv_mem hx) hxy) hx⟩)
        constructor
        intro x hx g
        exact (Subgroup.mem_normalizer_iff.mp (hH_norm_Q3 g.2) x.1).mp hx
      let πH : H →* H ⧸ Q3' := QuotientGroup.mk' Q3'
      let φH : H0' →* H ⧸ Q3' := πH.comp emb
      have hφH_inj : Function.Injective φH := by
        rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
        intro x hx
        have hxQ3 : (x.1.1 : G) ∈ Q₃ := (QuotientGroup.eq_one_iff (N := Q3') (emb x)).mp hx
        have hxH0 : (x.1.1 : G) ∈ H₀ := ⟨x.1, x.2, rfl⟩
        have : (x.1.1 : G) ∈ H₀ ⊓ Q₃ := ⟨hxH0, hxQ3⟩
        rw [hH0_inf_Q3, Subgroup.mem_bot] at this
        exact Subtype.ext (Subtype.ext this)
      have hφH_surj : Function.Surjective φH := by
        have hcard_eq : Nat.card H0' = Nat.card (H ⧸ Q3') := by
          have h1 := Subgroup.card_mul_index Q3'
          rw [Subgroup.index_eq_card] at h1
          have h2 : Nat.card Q3' * Nat.card H0' = Nat.card H := by
            rw [hQ3'_card, ← hH0_card_eq, mul_comm, hH_card]
          exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (h2.trans h1.symm)
        have htop : φH.range = ⊤ := by
          apply Subgroup.eq_top_of_le_card
          rw [← hcard_eq]
          exact le_of_eq (Nat.card_congr (MonoidHom.ofInjective hφH_inj).toEquiv)
        intro y; have hy : y ∈ φH.range := htop.symm ▸ Subgroup.mem_top y; exact hy
      let eHQ : H0' ≃* H ⧸ Q3' := MulEquiv.ofBijective φH ⟨hφH_inj, hφH_surj⟩
      have hQ3_comm_A : ⁅Q₃, A⁆ = Q₃ :=
        (coprime_action_sub_commutator_eq_self (d.elem q hq_mem) hA_norm_Q hA_cop_q
          hQ3_le_Q1 hQ3_ne (hA_le_H0.trans hH0_norm_Q3)).2
      have hQ3'_le_ds : ∀ t : ℕ, t ≤ m' + 1 → Q3' ≤ derivedSeries H t := by
        intro t ht
        induction t with
        | zero => rw [derivedSeries_zero]; exact le_top
        | succ t iht =>
          have hQ3_t : Q₃ ≤ (derivedSeries H t).map H.subtype := by
            intro x hx
            exact ⟨⟨x, Subgroup.mem_sup_right hx⟩, iht (by omega) hx, rfl⟩
          have hA_t : A ≤ (derivedSeries H t).map H.subtype := by
            have hle1 : derivedSeries H₀ m' ≤ derivedSeries H₀ t := derivedSeries_antitone H₀ (by omega)
            have hle2 : (derivedSeries H₀ t).map (Subgroup.inclusion (le_sup_left : H₀ ≤ H)) ≤ derivedSeries H t :=
              map_derivedSeries_le _ t
            rintro _ ⟨x, hx, rfl⟩
            exact ⟨⟨x.1, Subgroup.mem_sup_left x.2⟩, hle2 ⟨x, hle1 hx, rfl⟩, rfl⟩
          have hQ3_succ : Q₃ ≤ (derivedSeries H (t + 1)).map H.subtype := by
            rw [← hQ3_comm_A, derivedSeries_succ, Subgroup.map_commutator]
            exact Subgroup.commutator_mono hQ3_t hA_t
          intro x hx
          rcases hQ3_succ hx with ⟨y, hy, hyx⟩
          exact (Subtype.ext hyx) ▸ hy
      have hH_pf : ∀ i : ℕ, (Nat.card (derivedSeries H i)).primeFactors =
          (Nat.card (derivedSeries G (s + i))).primeFactors := by
        intro i
        have hmap_eq : (derivedSeries H i).map πH = (derivedSeries H0' i).map eHQ.toMonoidHom := by
          rw [map_derivedSeries_of_surjective πH (QuotientGroup.mk'_surjective _) i,
            map_derivedSeries_of_surjective eHQ.toMonoidHom eHQ.surjective i]
        have hr_iff : ∀ r ∈ dH0'.primes,
            syl r ≤ derivedSeries H i ↔ dH0'.sylow r ≤ derivedSeries H0' i := by
          intro r hr
          have hr_ne : r ≠ q := fun h => hq_not_H0' (h ▸ hr)
          rw [hsyl_ne r hr_ne]
          constructor
          · intro hle x hx
            have hxH : emb x ∈ derivedSeries H i := hle (Subgroup.mem_map_of_mem emb hx)
            have hxQ : eHQ x ∈ (derivedSeries H i).map πH := ⟨emb x, hxH, rfl⟩
            rw [hmap_eq] at hxQ
            rcases hxQ with ⟨y, hy, hyx⟩
            exact (eHQ.injective hyx) ▸ hy
          · intro hle
            rintro _ ⟨x, hx, rfl⟩
            exact map_derivedSeries_le emb i ⟨x, hle hx, rfl⟩
        rw [dH.normal_primeFactors_eq (derivedSeries H i)]
        have hH0'_pf_i := hH0'_pf i
        rw [dH0'.normal_primeFactors_eq (derivedSeries H0' i), hdL_pf (s + i)] at hH0'_pf_i
        ext r
        simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, dH, List.mem_append, List.mem_singleton]
        by_cases hrq : r = q
        · subst r
          simp only [hq_not_H0', false_or, true_and, hsyl_q]
          constructor
          · intro hle
            have hds_shift : ∀ k : ℕ, (derivedSeries H k).map H.subtype ≤ derivedSeries G (s + k) := by
              intro k
              induction k with
              | zero =>
                rw [derivedSeries_zero, Nat.add_zero]
                rintro _ ⟨x, _, rfl⟩; exact hH_le_ds x.2
              | succ k ihk =>
                rw [derivedSeries_succ, Nat.add_succ, derivedSeries_succ, Subgroup.map_commutator]
                exact Subgroup.commutator_mono ihk ihk
            have hle_s : Q₃ ≤ derivedSeries G (s + i) := fun x hx =>
              hds_shift i ⟨⟨x, Subgroup.mem_sup_right hx⟩, hle hx, rfl⟩
            have hq_dvd_Q3 : q ∣ Nat.card Q₃ := by
              obtain ⟨a, ha, hcard⟩ := hQ3_el.card_eq_pow
              rw [hcard]; exact dvd_pow_self q (by omega)
            have hq_dvd_ds : q ∣ Nat.card (derivedSeries G (s + i)) :=
              hq_dvd_Q3.trans (Subgroup.card_dvd_of_le hle_s)
            exact Nat.mem_primeFactors.mpr ⟨hq_pr, hq_dvd_ds, Nat.card_pos.ne'⟩
          · intro hq_in
            have hi_le : i ≤ m' + 1 := by
              by_contra hgt
              have hbot : derivedSeries G (s + i) = ⊥ :=
                eq_bot_iff.mpr ((derivedSeries_antitone G (by omega : K + 1 ≤ s + i)).trans (le_of_eq hK1_bot))
              rw [hbot, Subgroup.card_bot, Nat.primeFactors_one] at hq_in
              exact Finset.notMem_empty q hq_in
            exact hQ3'_le_ds i hi_le
        · simp only [hrq, or_false]
          have hmem_erase : r ∈ (Nat.card (derivedSeries G (s + i))).primeFactors.erase q ↔
              r ∈ (Nat.card (derivedSeries G (s + i))).primeFactors :=
            by simp [Finset.mem_erase, hrq]
          rw [← hmem_erase, ← hH0'_pf_i]
          simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
          constructor
          · rintro ⟨hr, hle⟩; exact ⟨hr, (hr_iff r hr).mp hle⟩
          · rintro ⟨hr, hle⟩; exact ⟨hr, (hr_iff r hr).mpr hle⟩
      exact ⟨E, H, hE_le_D, hH_le_ds, hH_cent_E, hE_card_bound, ⟨dH⟩, hH_pf⟩

/- Section 5: Chain iteration and the 4 * σ(G) bound for σ-reduced groups with large primes
(Proposition 6 of Jabara-Keller / Keller 1995) -/

/-- Sum of layer sizes of `d` at even offsets `j, j + 2, j + 4, ...`. -/
noncomputable def srLayerSum {G : Type} [Group G] [Finite G] (d : SRData G) (j : ℕ) : ℕ :=
  ∑ t ∈ Finset.range (d.primes.length + 1), (d.layerPrimes (j + 2 * t)).length

lemma SRData.srData_exists_unique_layer {G : Type} [Group G] [Finite G] (d : SRData G)
    {k p : ℕ} (hp : p ∈ d.primes) (hle : d.sylow p ≤ derivedSeries G k) :
    ∃! i : ℕ, k ≤ i ∧ p ∈ d.layerPrimes i := by
  let S := (Finset.range (d.primes.length + 1)).filter (fun i => d.sylow p ≤ derivedSeries G i)
  have hk_lt : k < d.primes.length := by
    by_contra hge
    have hbot : derivedSeries G k = ⊥ :=
      eq_bot_iff.mpr ((derivedSeries_antitone G (Nat.le_of_not_lt hge)).trans
        (le_of_eq d.srData_derivedSeries_length_eq_bot))
    rw [hbot] at hle
    exact (d.elem p hp).2.2.2 (eq_bot_iff.mpr hle)
  have hS_ne : S.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩⟩
  let m := S.max' hS_ne
  have hm_mem : m ∈ S := Finset.max'_mem S hS_ne
  have hm_le : d.sylow p ≤ derivedSeries G m := (Finset.mem_filter.mp hm_mem).2
  have hk_le_m : k ≤ m := Finset.le_max' S k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩)
  have hm_nle : ¬ d.sylow p ≤ derivedSeries G (m + 1) := by
    intro hle1
    have hm1_lt : m + 1 < d.primes.length := by
      by_contra hge
      have hbot : derivedSeries G (m + 1) = ⊥ :=
        eq_bot_iff.mpr ((derivedSeries_antitone G (Nat.le_of_not_lt hge)).trans
          (le_of_eq d.srData_derivedSeries_length_eq_bot))
      rw [hbot] at hle1
      exact (d.elem p hp).2.2.2 (eq_bot_iff.mpr hle1)
    have : m + 1 ≤ m := Finset.le_max' S (m + 1)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle1⟩)
    omega
  refine ⟨m, ⟨hk_le_m, (d.mem_layerPrimes_iff m p).mpr ⟨hp, hm_le, hm_nle⟩⟩, ?_⟩
  rintro i ⟨_, hi⟩
  have hi_spec := (d.mem_layerPrimes_iff i p).mp hi
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hi_spec.2.2 (hm_le.trans (derivedSeries_antitone G hlt))
  · exact hm_nle (hi_spec.2.1.trans (derivedSeries_antitone G hgt))

lemma SRData.srData_derivedSeries_primeFactors_card_eq {G : Type} [Group G] [Finite G] (d : SRData G) (k : ℕ) :
    (Nat.card (derivedSeries G k)).primeFactors.card =
      ∑ i ∈ Finset.Ico k (d.primes.length + 1), (d.layerPrimes i).length := by
  rw [d.normal_primeFactors_eq (derivedSeries G k)]
  have hbiUnion : (d.primes.filter (fun p => decide (d.sylow p ≤ derivedSeries G k))).toFinset =
      (Finset.Ico k (d.primes.length + 1)).biUnion (fun i => (d.layerPrimes i).toFinset) := by
    ext p
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_biUnion, Finset.mem_Ico]
    constructor
    · rintro ⟨hp, hle⟩
      obtain ⟨i, ⟨hki, hi⟩, _⟩ := d.srData_exists_unique_layer hp hle
      have hi_lt : i < d.primes.length + 1 := by
        by_contra hge
        have hnil := d.srData_layerPrimes_eq_nil_of_ge (by omega : d.primes.length ≤ i)
        rw [hnil] at hi; exact List.not_mem_nil hi
      exact ⟨i, ⟨hki, hi_lt⟩, hi⟩
    · rintro ⟨i, ⟨hki, _⟩, hi⟩
      have hspec := (d.mem_layerPrimes_iff i p).mp hi
      exact ⟨hspec.1, hspec.2.1.trans (derivedSeries_antitone G hki)⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Ico k (d.primes.length + 1)))
      (fun i => (d.layerPrimes i).toFinset) := by
    intro i _ j _ hij
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hpi hpj
    rw [List.mem_toFinset] at hpi hpj
    have hspec_i := (d.mem_layerPrimes_iff i p).mp hpi
    have hspec_j := (d.mem_layerPrimes_iff j p).mp hpj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hspec_i.2.2 (hspec_j.2.1.trans (derivedSeries_antitone G hlt))
    · exact hspec_j.2.2 (hspec_i.2.1.trans (derivedSeries_antitone G hgt))
  rw [hbiUnion, Finset.card_biUnion hdisj]
  apply Finset.sum_congr rfl
  intro i _
  exact List.toFinset_card_of_nodup (d.nodup.filter _)

lemma SRData.srData_derivedSeries_card_eq_add_srLayerSum {G : Type} [Group G] [Finite G]
    (d : SRData G) (k : ℕ) :
    (Nat.card (derivedSeries G k)).primeFactors.card = srLayerSum d k + srLayerSum d (k + 1) := by
  rw [d.srData_derivedSeries_primeFactors_card_eq k]
  have htail : ∀ m : ℕ, d.primes.length ≤ k + m → (d.layerPrimes (k + m)).length = 0 := fun m hm => by
    rw [d.srData_layerPrimes_eq_nil_of_ge hm, List.length_nil]
  have hsum_even_odd : ∀ M : ℕ,
      ∑ m ∈ Finset.range (2 * M), (d.layerPrimes (k + m)).length =
      (∑ t ∈ Finset.range M, (d.layerPrimes (k + 2 * t)).length) +
      (∑ t ∈ Finset.range M, (d.layerPrimes (k + 1 + 2 * t)).length) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [show 2 * (M + 1) = (2 * M + 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        ih, Finset.sum_range_succ, Finset.sum_range_succ]
      have h1 : k + (2 * M + 1) = k + 1 + 2 * M := by omega
      rw [h1]; ring
  have hLHS : ∑ i ∈ Finset.Ico k (d.primes.length + 1), (d.layerPrimes i).length =
      ∑ m ∈ Finset.range (2 * (d.primes.length + 1)), (d.layerPrimes (k + m)).length := by
    by_cases hk : k ≤ d.primes.length + 1
    · have h1 : ∑ i ∈ Finset.Ico k (d.primes.length + 1), (d.layerPrimes i).length =
          ∑ m ∈ Finset.range (d.primes.length + 1 - k), (d.layerPrimes (k + m)).length := by
        rw [Finset.sum_Ico_eq_sum_range]
      rw [h1]
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro m _ hm
      simp only [Finset.mem_range] at hm
      exact htail m (by omega)
    · have hIco : Finset.Ico k (d.primes.length + 1) = ∅ := Finset.Ico_eq_empty (by omega)
      rw [hIco, Finset.sum_empty]
      symm
      apply Finset.sum_eq_zero
      intro m _
      exact htail m (by omega)
  rw [hLHS, hsum_even_odd (d.primes.length + 1)]
  rfl

lemma SRData.srLayerSum_succ_two {G : Type} [Group G] [Finite G] (d : SRData G) (j : ℕ) :
    srLayerSum d j = (d.layerPrimes j).length + srLayerSum d (j + 2) := by
  simp only [srLayerSum]
  rw [Finset.sum_range_succ']
  simp only [Nat.mul_zero, Nat.add_zero]
  have hshift : ∑ t ∈ Finset.range d.primes.length, (d.layerPrimes (j + 2 * (t + 1))).length =
      ∑ t ∈ Finset.range (d.primes.length + 1), (d.layerPrimes (j + 2 + 2 * t)).length := by
    rw [Finset.sum_range_succ]
    have hzero : (d.layerPrimes (j + 2 + 2 * d.primes.length)).length = 0 := by
      rw [d.srData_layerPrimes_eq_nil_of_ge (by omega), List.length_nil]
    rw [hzero, add_zero]
    apply Finset.sum_congr rfl
    intro t _
    congr 2; omega
  rw [hshift, add_comm]

lemma srData_layerPrimes_length_eq_of_pf_eq {G H : Type} [Group G] [Finite G] [Group H] [Finite H]
    (dG : SRData G) (dH : SRData H) (s : ℕ)
    (hpf : ∀ i : ℕ, (Nat.card (derivedSeries H i)).primeFactors =
      (Nat.card (derivedSeries G (s + i))).primeFactors) :
    ∀ i : ℕ, (dH.layerPrimes i).length = (dG.layerPrimes (s + i)).length := by
  intro i
  have hset : (dH.layerPrimes i).toFinset = (dG.layerPrimes (s + i)).toFinset := by
    have hdiff_H : (dH.layerPrimes i).toFinset =
        (Nat.card (derivedSeries H i)).primeFactors \ (Nat.card (derivedSeries H (i + 1))).primeFactors := by
      rw [dH.normal_primeFactors_eq (derivedSeries H i), dH.normal_primeFactors_eq (derivedSeries H (i + 1))]
      ext p; simp only [List.mem_toFinset, Finset.mem_sdiff, List.mem_filter, decide_eq_true_eq,
        SRData.layerPrimes]
      tauto
    have hdiff_G : (dG.layerPrimes (s + i)).toFinset =
        (Nat.card (derivedSeries G (s + i))).primeFactors \
          (Nat.card (derivedSeries G (s + i + 1))).primeFactors := by
      rw [dG.normal_primeFactors_eq (derivedSeries G (s + i)),
        dG.normal_primeFactors_eq (derivedSeries G (s + i + 1))]
      ext p; simp only [List.mem_toFinset, Finset.mem_sdiff, List.mem_filter, decide_eq_true_eq,
        SRData.layerPrimes]
      tauto
    rw [hdiff_H, hdiff_G, hpf i, hpf (i + 1), Nat.add_assoc]
  rw [← List.toFinset_card_of_nodup (show (dH.layerPrimes i).Nodup from dH.nodup.filter _), hset,
    List.toFinset_card_of_nodup (show (dG.layerPrimes (s + i)).Nodup from dG.nodup.filter _)]

/-- Chain extraction using Keller Lemma 4 + Frobenius Rank Lemma:
if every prime of `G` is `≥ p_min`, `s ≥ 2`, and `|(derivedSeries G (s+1)).primeFactors| < p_min`,
then `derivedSeries G s` contains an element `g` whose order has at least `srLayerSum d s` prime factors. -/
lemma keller_chain_elem (p_min : ℕ) :
    ∀ (M : ℕ) (G : Type) [Group G] [Finite G] (d : SRData G) (s : ℕ),
      (Nat.card (derivedSeries G s)).primeFactors.card = M →
      (∀ r ∈ d.primes, p_min ≤ r) →
      2 ≤ s →
      (Nat.card (derivedSeries G (s + 1))).primeFactors.card < p_min →
      ∃ g ∈ derivedSeries G s, srLayerSum d s ≤ (orderOf g).primeFactors.card := by
  intro M
  induction M using Nat.strongRecOn with
  | ind M ih =>
    intro G _ _ d s hM hmin hs hlt
    by_cases hM0 : M = 0
    · have hsum0 : srLayerSum d s = 0 := by
        have h1 := d.srData_derivedSeries_card_eq_add_srLayerSum s
        rw [hM, hM0] at h1; omega
      exact ⟨1, (derivedSeries G s).one_mem, by rw [hsum0]; exact Nat.zero_le _⟩
    · let D := d.subProd (d.layerPrimes s)
      have hD_card : ∀ p ∈ d.layerPrimes s, p ^ (nonCentralCount d s p + 1) ≤ Nat.card ↥(D ⊓ d.sylow p) := by
        intro p hp
        have hp_mem : p ∈ d.primes := ((d.mem_layerPrimes_iff s p).mp hp).1
        have hinf : D ⊓ d.sylow p = d.sylow p := inf_eq_right.mpr (d.sylow_le_subProd hp)
        rw [hinf]
        have hnc_lt : nonCentralCount d s p < p_min := by
          have hnc_le : nonCentralCount d s p ≤ (Nat.card (derivedSeries G (s + 1))).primeFactors.card := by
            rw [d.normal_primeFactors_eq (derivedSeries G (s + 1))]
            have hnod_nc : (d.primes.filter (fun q =>
                decide (d.sylow q ≤ derivedSeries G (s + 1) ∧
                  ¬ d.sylow p ≤ Subgroup.centralizer (d.sylow q : Set G)))).Nodup := d.nodup.filter _
            rw [nonCentralCount, ← List.toFinset_card_of_nodup hnod_nc]
            apply Finset.card_le_card
            intro q hq
            simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hq ⊢
            exact ⟨hq.1, hq.2.1⟩
          omega
        exact (Nat.pow_le_pow_right (d.elem p hp_mem).1.pos hnc_lt).trans
          (d.srData_layer_card_ge_pow hmin hs hp)
      obtain ⟨E, H, hE_le_D, hH_le_ds, hH_cent_E, hE_card, ⟨dH⟩, hH_pf⟩ :=
        keller_lemma4 _ G d s D rfl le_rfl hD_card
      have hEP_el : ∀ p ∈ d.layerPrimes s, IsElemAbelian p (E ⊓ d.sylow p) := by
        intro p hp
        have hp_mem : p ∈ d.primes := ((d.mem_layerPrimes_iff s p).mp hp).1
        have hcard_ge : p ≤ Nat.card ↥(E ⊓ d.sylow p) := by
          have h1 := hD_card p hp
          have h2 := hE_card p hp
          rw [pow_succ, mul_comm] at h1
          have hpos : 0 < p ^ nonCentralCount d s p := pow_pos (d.elem p hp_mem).1.pos _
          exact Nat.le_of_mul_le_mul_right (h1.trans h2) hpos
        have hne : E ⊓ d.sylow p ≠ ⊥ := by
          intro hbot; rw [hbot, Subgroup.card_bot] at hcard_ge
          exact absurd hcard_ge (by have := (d.elem p hp_mem).1.two_le; omega)
        exact ⟨(d.elem p hp_mem).1,
          fun x hx y hy => (d.elem p hp_mem).2.1 x hx.2 y hy.2,
          fun x hx => (d.elem p hp_mem).2.2.1 x hx.2, hne⟩
      obtain ⟨g₁, hg₁_mem, hg₁_ord⟩ := SRData.exists_elem_prod_primes (d.layerPrimes s) (d.nodup.filter _)
        (fun p => E ⊓ d.sylow p) hEP_el
        (fun p hp q hq x hx y hy => d.layerPrimes_commute hp hq x hx.2 y hy.2)
      have hg₁_E : g₁ ∈ E := by
        have hle : (d.layerPrimes s).foldr (fun p acc => (E ⊓ d.sylow p) ⊔ acc) ⊥ ≤ E := by
          have aux : ∀ l : List ℕ, l.foldr (fun p acc => (E ⊓ d.sylow p) ⊔ acc) ⊥ ≤ E := by
            intro l; induction l with
            | nil => exact bot_le
            | cons a t iht => exact sup_le inf_le_left iht
          exact aux _
        exact hle hg₁_mem
      have hg₁_ds : g₁ ∈ derivedSeries G s :=
        (d.subProd_le_of_forall (fun p hp => ((d.mem_layerPrimes_iff s p).mp hp).2.1)) (hE_le_D hg₁_E)
      have hH_min : ∀ r ∈ dH.primes, p_min ≤ r := by
        intro r hr
        have h1 : r ∈ (Nat.card (derivedSeries H 0)).primeFactors := by
          rw [derivedSeries_zero, Subgroup.card_top, dH.primeFactors_eq]
          exact List.mem_toFinset.mpr hr
        rw [hH_pf 0, Nat.add_zero, d.normal_primeFactors_eq (derivedSeries G s)] at h1
        exact hmin r (List.mem_filter.mp (List.mem_toFinset.mp h1)).1
      have hH_ds3_lt : (Nat.card (derivedSeries H 3)).primeFactors.card < p_min := by
        rw [hH_pf 3]
        have hdvd : Nat.card (derivedSeries G (s + 3)) ∣ Nat.card (derivedSeries G (s + 1)) :=
          Subgroup.card_dvd_of_le (derivedSeries_antitone G (by omega))
        exact (primeFactors_card_le_of_dvd Nat.card_pos.ne' hdvd).trans_lt hlt
      have hlayer_s_ne : (d.layerPrimes s).length ≠ 0 := by
        intro h0
        have hds_eq : derivedSeries G s = derivedSeries G (s + 1) := by
          suffices hcard_le : Nat.card (derivedSeries G s) ≤ Nat.card (derivedSeries G (s + 1)) from
            (Subgroup.eq_of_le_of_card_ge (derivedSeries_antitone G (Nat.le_succ s)) hcard_le).symm
          have hsub : derivedSeries G s ≤ derivedSeries G (s + 1) := by
            rw [d.normal_eq_subProd (derivedSeries G s)]
            apply d.subProd_le_of_forall
            intro p hp
            have h1 := List.mem_filter.mp hp
            by_contra hnle
            have hp_ls : p ∈ d.layerPrimes s :=
              (d.mem_layerPrimes_iff s p).mpr ⟨h1.1, of_decide_eq_true h1.2, hnle⟩
            have hnil : d.layerPrimes s = [] := List.eq_nil_of_length_eq_zero h0
            rw [hnil] at hp_ls; exact List.not_mem_nil hp_ls
          exact Subgroup.card_le_of_le hsub
        have hconst : ∀ t : ℕ, derivedSeries G (s + t) = derivedSeries G s := by
          intro t
          induction t with
          | zero => simp
          | succ t iht =>
            rw [Nat.add_succ, derivedSeries_succ, iht, ← derivedSeries_succ, ← hds_eq]
        have hbot_s : derivedSeries G s = ⊥ := by
          have h1 := hconst d.primes.length
          have h2 : derivedSeries G (s + d.primes.length) = ⊥ :=
            eq_bot_iff.mpr ((derivedSeries_antitone G (Nat.le_add_left _ _)).trans
              (le_of_eq d.srData_derivedSeries_length_eq_bot))
          rw [h2] at h1; exact h1.symm
        rw [hbot_s, Subgroup.card_bot, Nat.primeFactors_one, Finset.card_empty] at hM
        exact hM0 hM.symm
      have hM2_lt : (Nat.card (derivedSeries H 2)).primeFactors.card < M := by
        rw [hH_pf 2, ← hM, d.srData_derivedSeries_card_eq_add_srLayerSum (s + 2),
          d.srData_derivedSeries_card_eq_add_srLayerSum s, d.srLayerSum_succ_two s]
        have hle_s1 : srLayerSum d (s + 2 + 1) ≤ srLayerSum d (s + 1) := by
          rw [d.srLayerSum_succ_two (s + 1), show s + 2 + 1 = s + 1 + 2 by omega]; omega
        omega
      obtain ⟨g₂', hg₂'_mem, hg₂'_card⟩ := ih _ hM2_lt H dH 2 rfl hH_min le_rfl hH_ds3_lt
      let g₂ : G := g₂'.1
      have hg₂_H : g₂ ∈ H := g₂'.2
      have hg₂_ord_eq : orderOf g₂ = orderOf g₂' := Subgroup.orderOf_coe g₂'
      have hcomm12 : Commute g₁ g₂ := hH_cent_E hg₂_H g₁ hg₁_E
      have hcop12 : Nat.Coprime (orderOf g₁) (orderOf g₂) := by
        rw [hg₁_ord, hg₂_ord_eq]
        refine Nat.coprime_list_prod_left_iff.mpr ?_
        intro p hp
        have hp_mem : p ∈ d.primes := ((d.mem_layerPrimes_iff s p).mp hp).1
        have hp_pr : p.Prime := (d.elem p hp_mem).1
        rw [hp_pr.coprime_iff_not_dvd]
        intro hdvd
        have hord_dvd_ds2 : orderOf g₂' ∣ Nat.card (derivedSeries H 2) :=
          (derivedSeries H 2).orderOf_dvd_natCard hg₂'_mem
        have hp_pf : p ∈ (Nat.card (derivedSeries H 2)).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hp_pr, hdvd.trans hord_dvd_ds2, Nat.card_pos.ne'⟩
        rw [hH_pf 2, d.normal_primeFactors_eq (derivedSeries G (s + 2))] at hp_pf
        have hle2 : d.sylow p ≤ derivedSeries G (s + 2) :=
          of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hp_pf)).2
        exact ((d.mem_layerPrimes_iff s p).mp hp).2.2 (hle2.trans (derivedSeries_antitone G (by omega)))
      refine ⟨g₁ * g₂, (derivedSeries G s).mul_mem hg₁_ds (hH_le_ds hg₂_H), ?_⟩
      have hord_mul : orderOf (g₁ * g₂) = orderOf g₁ * orderOf g₂ :=
        hcomm12.orderOf_mul_eq_mul_orderOf_of_coprime hcop12
      have hpf_mul : (orderOf (g₁ * g₂)).primeFactors.card =
          (orderOf g₁).primeFactors.card + (orderOf g₂).primeFactors.card := by
        rw [hord_mul, Nat.primeFactors_mul (orderOf_pos g₁).ne' (orderOf_pos g₂).ne',
          Finset.card_union_of_disjoint]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        have h1 := (Nat.mem_primeFactors.mp hp1).2.1
        have h2 := (Nat.mem_primeFactors.mp hp2).2.1
        exact (Nat.mem_primeFactors.mp hp1).1.not_dvd_one
          (hcop12.gcd_eq_one ▸ Nat.dvd_gcd h1 h2)
      have hg1_pf_card : (orderOf g₁).primeFactors.card = (d.layerPrimes s).length := by
        rw [hg₁_ord]
        have haux : ∀ l : List ℕ, l.Nodup → (∀ p ∈ l, p.Prime) → l.prod.primeFactors = l.toFinset := by
          intro l hnod hpr
          induction l with
          | nil => simp
          | cons a t iht =>
            simp only [List.prod_cons, List.toFinset_cons]
            have ha := hpr a List.mem_cons_self
            have ht_ne : t.prod ≠ 0 := List.prod_ne_zero (fun h0 => (hpr 0 (List.mem_cons_of_mem a h0)).ne_zero rfl)
            rw [Nat.primeFactors_mul ha.ne_zero ht_ne, ha.primeFactors,
              iht (List.nodup_cons.mp hnod).2 (fun r hr => hpr r (List.mem_cons_of_mem a hr)),
              Finset.singleton_union]
        rw [haux (d.layerPrimes s) (d.nodup.filter _)
            (fun p hp => (d.elem p ((d.mem_layerPrimes_iff s p).mp hp).1).1),
          List.toFinset_card_of_nodup (show (d.layerPrimes s).Nodup from d.nodup.filter _)]
      have hsr_H_eq : srLayerSum dH 2 = srLayerSum d (s + 2) := by
        have hlen_eq := srData_layerPrimes_length_eq_of_pf_eq d dH s hH_pf
        let Mmax := max d.primes.length dH.primes.length + 1
        have h1 : srLayerSum dH 2 = ∑ t ∈ Finset.range Mmax, (dH.layerPrimes (2 + 2 * t)).length := by
          apply Finset.sum_subset (Finset.range_mono (by omega))
          intro t _ ht
          simp only [Finset.mem_range] at ht
          rw [dH.srData_layerPrimes_eq_nil_of_ge (by omega), List.length_nil]
        have h2 : srLayerSum d (s + 2) = ∑ t ∈ Finset.range Mmax, (d.layerPrimes (s + 2 + 2 * t)).length := by
          apply Finset.sum_subset (Finset.range_mono (by omega))
          intro t _ ht
          simp only [Finset.mem_range] at ht
          rw [d.srData_layerPrimes_eq_nil_of_ge (by omega), List.length_nil]
        rw [h1, h2]
        apply Finset.sum_congr rfl
        intro t _
        rw [hlen_eq (2 + 2 * t), Nat.add_assoc]
      rw [d.srLayerSum_succ_two s, hpf_mul, hg1_pf_card, hg₂_ord_eq, ← hsr_H_eq]
      exact Nat.add_le_add_left hg₂'_card _

/-- For a `σ`-reduced group whose primes are all `> 2 * maxOrderPrimes G`,
`|(Nat.card G).primeFactors| ≤ 4 * maxOrderPrimes G`. -/
lemma SRData.srData_card_primeFactors_le_four_mul {G : Type} [Group G] [Finite G] (d : SRData G)
    (hmin : ∀ r ∈ d.primes, 2 * maxOrderPrimes G < r) :
    (Nat.card G).primeFactors.card ≤ 4 * maxOrderPrimes G := by
  let n := maxOrderPrimes G
  have hnu : ∀ t : ℕ, ∀ j : ℕ, 2 ≤ j → d.primes.length + 1 - j ≤ t → srLayerSum d j ≤ n := by
    intro t
    induction t with
    | zero =>
      intro j _ hj
      have hge : d.primes.length + 1 ≤ j := by omega
      simp only [srLayerSum]
      have h0 : ∑ k ∈ Finset.range (d.primes.length + 1), (d.layerPrimes (j + 2 * k)).length = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        rw [d.srData_layerPrimes_eq_nil_of_ge (by omega), List.length_nil]
      rw [h0]; exact Nat.zero_le _
    | succ t iht =>
      intro j hj hle
      have h1 : srLayerSum d (j + 1) ≤ n := iht (j + 1) (by omega) (by omega)
      have h2 : srLayerSum d (j + 2) ≤ n := iht (j + 2) (by omega) (by omega)
      have hds1 : (Nat.card (derivedSeries G (j + 1))).primeFactors.card < 2 * n + 1 := by
        rw [d.srData_derivedSeries_card_eq_add_srLayerSum (j + 1), show j + 1 + 1 = j + 2 by omega]
        omega
      obtain ⟨g, _, hg⟩ := keller_chain_elem (2 * n + 1) _ G d j rfl
        (fun r hr => hmin r hr) hj hds1
      exact hg.trans (orderOf_primeFactors_card_le_max G g)
  have hnu2 : srLayerSum d 2 ≤ n := hnu (d.primes.length + 1) 2 le_rfl (by omega)
  have hnu3 : srLayerSum d 3 ≤ n := hnu (d.primes.length + 1) 3 (by omega) (by omega)
  have hl0 : (d.layerPrimes 0).length ≤ n := d.layerPrimes_length_le_maxOrderPrimes 0
  have hl1 : (d.layerPrimes 1).length ≤ n := d.layerPrimes_length_le_maxOrderPrimes 1
  have htot : (Nat.card G).primeFactors.card =
      (d.layerPrimes 0).length + (d.layerPrimes 1).length + srLayerSum d 2 + srLayerSum d 3 := by
    have h0 := d.srData_derivedSeries_card_eq_add_srLayerSum 0
    rw [derivedSeries_zero, Subgroup.card_top, d.srLayerSum_succ_two 0, show (0 : ℕ) + 1 = 1 by rfl,
      d.srLayerSum_succ_two 1, show (0 : ℕ) + 2 = 2 by rfl, show (1 : ℕ) + 2 = 3 by rfl] at h0
    omega
  omega

/- Section 6: Final linear bound (C = 5) for every finite solvable group -/

theorem keller_linear_bound_five :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (G : Type) [Group G] [Finite G], Group.IsSolvable G →
      ∃ g : G, ((Nat.card G).primeFactors.card : ℝ) ≤
        C * ((orderOf g).primeFactors.card : ℝ) := by
  refine ⟨5, by norm_num, fun G _ _ hsolv => ?_⟩
  let n := maxOrderPrimes G
  obtain ⟨g, hg⟩ := exists_elem_maxOrderPrimes G
  refine ⟨g, ?_⟩
  rw [hg]
  suffices hnat : (Nat.card G).primeFactors.card ≤ 5 * n by
    exact_mod_cast hnat
  by_cases hn0 : n = 0
  · have hG1 : Nat.card G = 1 := card_eq_one_of_maxOrderPrimes_eq_zero G hn0
    rw [hG1, Nat.primeFactors_one, Finset.card_empty]
    exact Nat.zero_le _
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    let π : ℕ → Prop := fun p => 2 * n < p
    obtain ⟨K, hKhall⟩ := exists_hall_pi π (Nat.card G) G rfl
    have hKsolv : Group.IsSolvable K := inferInstance
    obtain ⟨U, hUpf, ⟨dU⟩⟩ := exists_srData_subgroup (Nat.card K) K rfl
    have hU_max : maxOrderPrimes U ≤ n :=
      (maxOrderPrimes_mono_subgroup U).trans (maxOrderPrimes_mono_subgroup K)
    have hU_min : ∀ r ∈ dU.primes, 2 * maxOrderPrimes U < r := by
      intro r hr
      have hr_pf : r ∈ (Nat.card K).primeFactors := by
        rw [← hUpf, dU.primeFactors_eq]; exact List.mem_toFinset.mpr hr
      have hspec := Nat.mem_primeFactors.mp hr_pf
      have hπr : 2 * n < r := hKhall.1 r hspec.1 hspec.2.1
      omega
    have hK_card : (Nat.card K).primeFactors.card ≤ 4 * n := by
      rw [← hUpf]
      exact (dU.srData_card_primeFactors_le_four_mul hU_min).trans (Nat.mul_le_mul_left 4 hU_max)
    have hsub : (Nat.card G).primeFactors ⊆
        (Nat.card K).primeFactors ∪ (Finset.Icc 1 (2 * n)).filter Nat.Prime := by
      intro p hp
      have hspec := Nat.mem_primeFactors.mp hp
      rw [Finset.mem_union]
      by_cases hbig : 2 * n < p
      · left
        refine Nat.mem_primeFactors.mpr ⟨hspec.1, ?_, Nat.card_pos.ne'⟩
        have hmul := Subgroup.card_mul_index K
        rw [← hmul] at hspec
        rcases hspec.1.dvd_mul.mp hspec.2.1 with hdK | hdIdx
        · exact hdK
        · exact absurd hbig (hKhall.2 p hspec.1 hdIdx)
      · right
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hspec.1.one_lt.le, Nat.le_of_not_lt hbig⟩, hspec.1⟩
    have hsmall : ((Finset.Icc 1 (2 * n)).filter Nat.Prime).card ≤ n :=
      card_primes_le_two_mul n hn1
    calc (Nat.card G).primeFactors.card
        ≤ ((Nat.card K).primeFactors ∪ (Finset.Icc 1 (2 * n)).filter Nat.Prime).card :=
          Finset.card_le_card hsub
      _ ≤ (Nat.card K).primeFactors.card + ((Finset.Icc 1 (2 * n)).filter Nat.Prime).card :=
          Finset.card_union_le _ _
      _ ≤ 4 * n + n := Nat.add_le_add hK_card hsmall
      _ = 5 * n := by omega

end OMA.P_mo_275054_R2_H3

theorem OMA.solution : OMA.R_mo_275054_R2.H3 :=
  OMA.P_mo_275054_R2_H3.keller_linear_bound_five
