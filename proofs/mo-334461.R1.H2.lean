import OMAReductions.R_mo_334461_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_334461_R1_H2

open OMA.S_mo_334461 (FinGrpFun InSigma IsTGroup conv quotVal)

private theorem exists_prime_unit_of_prime (q N : ℕ) (hq : Nat.Prime q) :
    ∃ (p : ℕ), Nat.Prime p ∧ N < p ∧
      ∃ (ζ : (ZMod p)ˣ), ζ ≠ 1 ∧ ζ ^ q = 1 := by
  let M : ℕ := q * (N + 1).factorial
  have hM_ge : 2 ≤ M := by
    dsimp [M]
    have h1 := hq.two_le
    have h2 := Nat.factorial_pos (N + 1)
    nlinarith
  let T : ℕ := ∑ k ∈ Finset.range (q - 1), M ^ k
  let S : ℕ := ∑ k ∈ Finset.range q, M ^ k
  have hq1 : q = (q - 1) + 1 := by
    have := hq.two_le
    omega
  have hS_eq : S = M * T + 1 := by
    dsimp [S, T]
    conv_lhs => rw [hq1, Finset.sum_range_succ']
    have hpow : ∀ k : ℕ, M ^ (k + 1) = M * M ^ k := fun k => by ring
    simp_rw [hpow, ← Finset.mul_sum, pow_zero]
  have hT_pos : 1 ≤ T := by
    have h0 : 0 ∈ Finset.range (q - 1) := Finset.mem_range.mpr (by have := hq.two_le; omega)
    have hle := Finset.single_le_sum (fun k _ => Nat.zero_le (M ^ k)) h0
    simpa only [pow_zero] using hle
  have hS_gt : 1 < S := by
    rw [hS_eq]
    nlinarith
  let p : ℕ := S.minFac
  have hp : Nat.Prime p := Nat.minFac_prime (by omega)
  have hpS : p ∣ S := Nat.minFac_dvd S
  have hpM : ¬ p ∣ M := by
    intro hdiv
    have h1 : p ∣ M * T := dvd_mul_of_dvd_left hdiv T
    have h2 : p ∣ 1 := (Nat.dvd_add_right h1).mp (hS_eq ▸ hpS)
    exact hp.not_dvd_one h2
  have hpq : p ≠ q := fun h => hpM (h ▸ dvd_mul_right q _)
  have hpN : N < p := by
    by_contra hle
    have hle' : p ≤ N := Nat.le_of_not_lt hle
    have hfac : p ∣ (N + 1).factorial := Nat.dvd_factorial hp.pos (by omega)
    exact hpM (dvd_mul_of_dvd_right hfac q)
  have _ : Fact (Nat.Prime p) := ⟨hp⟩
  have hSp : (S : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff S p).mpr hpS
  have hS_cast : (S : ZMod p) = ∑ k ∈ Finset.range q, (M : ZMod p) ^ k := by
    dsimp [S]
    push_cast
    rfl
  have hMq : (M : ZMod p) ^ q = 1 := by
    have hgeom := geom_sum_mul (M : ZMod p) q
    rw [← hS_cast, hSp, zero_mul] at hgeom
    exact sub_eq_zero.mp hgeom.symm
  have hmul1 : (M : ZMod p) * (M : ZMod p) ^ (q - 1) = 1 := by
    have hpow : (M : ZMod p) * (M : ZMod p) ^ (q - 1) = (M : ZMod p) ^ ((q - 1) + 1) := by ring
    rw [hpow, ← hq1, hMq]
  have hmul2 : (M : ZMod p) ^ (q - 1) * (M : ZMod p) = 1 := by rw [mul_comm, hmul1]
  let ζ : (ZMod p)ˣ := ⟨(M : ZMod p), (M : ZMod p) ^ (q - 1), hmul1, hmul2⟩
  have hζq : ζ ^ q = 1 := Units.ext (by simp [ζ, hMq])
  have hζ1 : ζ ≠ 1 := by
    intro h1
    have hM1 : (M : ZMod p) = 1 := congrArg Units.val h1
    have hqp : (q : ZMod p) = 0 := by
      have hsum : (S : ZMod p) = (q : ZMod p) := by
        rw [hS_cast]
        simp [hM1]
      exact hsum ▸ hSp
    have hp_dvd_q : p ∣ q := (ZMod.natCast_eq_zero_iff q p).mp hqp
    rcases (Nat.dvd_prime hq).mp hp_dvd_q with h | h
    · exact hp.ne_one h
    · exact hpq h
  exact ⟨p, hp, hpN, ζ, hζ1, hζq⟩

private theorem exists_nontrivial_hom_zmod_units (G : Type) [CommGroup G] [Finite G]
    [Nontrivial G] :
    ∃ (p : ℕ) (_ : Fact (Nat.Prime p)), ¬ (p ∣ Nat.card G) ∧
      ∃ (φ : G →* (ZMod p)ˣ), ∃ g : G, φ g ≠ 1 := by
  classical
  obtain ⟨ι, _, n, hn, ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite G
  have hι : Nonempty ι := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have hsub : Subsingleton ((i : ι) → Multiplicative (ZMod (n i))) :=
      ⟨fun f₁ f₂ => funext fun i => (hempty.false i).elim⟩
    have hsubG : Subsingleton G := e.toEquiv.subsingleton
    exact not_subsingleton G hsubG
  obtain ⟨i₀⟩ := hι
  have hm : 1 < n i₀ := hn i₀
  let q : ℕ := (n i₀).minFac
  have hq : Nat.Prime q := Nat.minFac_prime (by omega)
  have hqm : q ∣ n i₀ := Nat.minFac_dvd (n i₀)
  obtain ⟨p, hp, hpN, ζ, hζ1, hζq⟩ := exists_prime_unit_of_prime q (Nat.card G) hq
  have _ : Fact (Nat.Prime p) := ⟨hp⟩
  have _ : Fact (1 < q) := ⟨hq.one_lt⟩
  have _ : NeZero q := ⟨hq.ne_zero⟩
  have hpG : ¬ (p ∣ Nat.card G) := Nat.not_dvd_of_pos_of_lt Nat.card_pos hpN
  have hpow_mod : ∀ k : ℕ, ζ ^ (k % q) = ζ ^ k := by
    intro k
    conv_rhs => rw [← Nat.div_add_mod k q]
    rw [pow_add, pow_mul, hζq, one_pow, one_mul]
  let ψ : Multiplicative (ZMod q) →* (ZMod p)ˣ :=
    { toFun := fun x => ζ ^ (Multiplicative.toAdd x).val
      map_one' := by
        change ζ ^ (0 : ZMod q).val = 1
        rw [ZMod.val_zero, pow_zero]
      map_mul' := by
        intro x y
        change ζ ^ (Multiplicative.toAdd x + Multiplicative.toAdd y).val =
          ζ ^ (Multiplicative.toAdd x).val * ζ ^ (Multiplicative.toAdd y).val
        rw [ZMod.val_add, hpow_mod, pow_add] }
  let castRing := ZMod.castHom hqm (ZMod q)
  let c : Multiplicative (ZMod (n i₀)) →* Multiplicative (ZMod q) :=
    { toFun := fun x => Multiplicative.ofAdd (castRing (Multiplicative.toAdd x))
      map_one' := by
        change Multiplicative.ofAdd (castRing 0) = 1
        rw [map_zero]
        rfl
      map_mul' := by
        intro x y
        change Multiplicative.ofAdd (castRing (Multiplicative.toAdd x + Multiplicative.toAdd y)) = _
        rw [map_add]
        rfl }
  let π : ((i : ι) → Multiplicative (ZMod (n i))) →* Multiplicative (ZMod (n i₀)) :=
    Pi.evalMonoidHom (fun i => Multiplicative (ZMod (n i))) i₀
  let φ : G →* (ZMod p)ˣ := ψ.comp (c.comp (π.comp e.toMonoidHom))
  let v : (i : ι) → Multiplicative (ZMod (n i)) :=
    Pi.mulSingle (M := fun i => Multiplicative (ZMod (n i))) i₀
      (Multiplicative.ofAdd (1 : ZMod (n i₀)))
  let g₀ : G := e.symm v
  have hg₀ : φ g₀ ≠ 1 := by
    have he : e g₀ = v := e.apply_symm_apply v
    have hπ : π (e g₀) = Multiplicative.ofAdd (1 : ZMod (n i₀)) := by
      rw [he]
      exact Pi.mulSingle_eq_same (M := fun i => Multiplicative (ZMod (n i))) i₀
        (Multiplicative.ofAdd (1 : ZMod (n i₀)))
    have hc : c (π (e g₀)) = Multiplicative.ofAdd (1 : ZMod q) := by
      rw [hπ]
      change Multiplicative.ofAdd (castRing 1) = Multiplicative.ofAdd 1
      rw [map_one]
    have hφg : φ g₀ = ζ := by
      change ψ (c (π (e g₀))) = ζ
      rw [hc]
      change ζ ^ (1 : ZMod q).val = ζ
      rw [ZMod.val_one, pow_one]
    rw [hφg]
    exact hζ1
  exact ⟨p, ⟨hp⟩, hpG, φ, g₀, hg₀⟩

private structure SD (p : ℕ) (G : Type) [Group G] (φ : G →* (ZMod p)ˣ) : Type where
  a : ZMod p
  x : G

private theorem SD.ext {p : ℕ} {G : Type} [Group G] {φ : G →* (ZMod p)ˣ} {u v : SD p G φ}
    (ha : u.a = v.a) (hx : u.x = v.x) : u = v := by
  cases u
  cases v
  simp only [SD.mk.injEq]
  exact ⟨ha, hx⟩

private instance instGroupSD {p : ℕ} [Fact (Nat.Prime p)] {G : Type} [Group G]
    {φ : G →* (ZMod p)ˣ} : Group (SD p G φ) where
  mul u v := ⟨u.a + (φ u.x).val * v.a, u.x * v.x⟩
  one := ⟨0, 1⟩
  inv u := ⟨-(φ u.x⁻¹).val * u.a, u.x⁻¹⟩
  mul_assoc u v w := by
    apply SD.ext
    · change (u.a + (φ u.x).val * v.a) + (φ (u.x * v.x)).val * w.a =
        u.a + (φ u.x).val * (v.a + (φ v.x).val * w.a)
      rw [map_mul, Units.val_mul]
      ring
    · exact mul_assoc u.x v.x w.x
  one_mul u := by
    apply SD.ext
    · change (0 : ZMod p) + (φ 1).val * u.a = u.a
      rw [map_one, Units.val_one, one_mul, zero_add]
    · exact one_mul u.x
  mul_one u := by
    apply SD.ext
    · change u.a + (φ u.x).val * 0 = u.a
      ring
    · exact mul_one u.x
  inv_mul_cancel u := by
    apply SD.ext
    · change -(φ u.x⁻¹).val * u.a + (φ u.x⁻¹).val * u.a = 0
      ring
    · exact inv_mul_cancel u.x

private def sdEquivProd (p : ℕ) (G : Type) [Group G] (φ : G →* (ZMod p)ˣ) :
    SD p G φ ≃ ZMod p × G where
  toFun u := (u.a, u.x)
  invFun q := ⟨q.1, q.2⟩
  left_inv u := by cases u; rfl
  right_inv q := by cases q; rfl

private instance instFiniteSD {p : ℕ} [Fact (Nat.Prime p)] {G : Type} [Group G] [Finite G]
    {φ : G →* (ZMod p)ˣ} : Finite (SD p G φ) :=
  Finite.of_equiv (ZMod p × G) (sdEquivProd p G φ).symm

private theorem card_SD {p : ℕ} [Fact (Nat.Prime p)] {G : Type} [Group G] [Finite G]
    {φ : G →* (ZMod p)ˣ} : Nat.card (SD p G φ) = p * Nat.card G := by
  rw [Nat.card_congr (sdEquivProd p G φ), Nat.card_prod, Nat.card_zmod]

private def sndHom (p : ℕ) [Fact (Nat.Prime p)] (G : Type) [Group G]
    (φ : G →* (ZMod p)ˣ) : SD p G φ →* G where
  toFun u := u.x
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem sndHom_surjective (p : ℕ) [Fact (Nat.Prime p)] (G : Type) [Group G]
    (φ : G →* (ZMod p)ˣ) : Function.Surjective (sndHom p G φ) :=
  fun x => ⟨⟨0, x⟩, rfl⟩

private def PSub (p : ℕ) [Fact (Nat.Prime p)] (G : Type) [Group G]
    (φ : G →* (ZMod p)ˣ) : Subgroup (SD p G φ) :=
  (sndHom p G φ).ker

private instance normal_PSub {p : ℕ} [Fact (Nat.Prime p)] {G : Type} [Group G]
    {φ : G →* (ZMod p)ˣ} : (PSub p G φ).Normal :=
  MonoidHom.normal_ker (sndHom p G φ)

private theorem card_PSub {p : ℕ} [Fact (Nat.Prime p)] {G : Type} [Group G]
    {φ : G →* (ZMod p)ˣ} : Nat.card (PSub p G φ) = p := by
  let e : PSub p G φ ≃ ZMod p :=
    { toFun := fun u => u.1.a
      invFun := fun a => ⟨⟨a, 1⟩, rfl⟩
      left_inv := fun ⟨⟨a, x⟩, hx⟩ => by
        change x = 1 at hx
        subst hx
        rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_zmod]

private noncomputable def quotPSubEquiv (p : ℕ) [Fact (Nat.Prime p)] (G : Type) [Group G]
    (φ : G →* (ZMod p)ˣ) : (SD p G φ ⧸ PSub p G φ) ≃* G :=
  QuotientGroup.quotientKerEquivOfSurjective (sndHom p G φ) (sndHom_surjective p G φ)

private def CSub (p : ℕ) [Fact (Nat.Prime p)] (G : Type) [CommGroup G]
    (φ : G →* (ZMod p)ˣ) : Subgroup (SD p G φ) where
  carrier := { u | u.a = 0 ∧ φ u.x = 1 }
  one_mem' := ⟨rfl, map_one φ⟩
  mul_mem' := by
    rintro u v ⟨hua, hux⟩ ⟨hva, hvx⟩
    refine ⟨?_, ?_⟩
    · change u.a + (φ u.x).val * v.a = 0
      rw [hua, hva, mul_zero, add_zero]
    · change φ (u.x * v.x) = 1
      rw [map_mul, hux, hvx, one_mul]
  inv_mem' := by
    rintro u ⟨hua, hux⟩
    refine ⟨?_, ?_⟩
    · change -(φ u.x⁻¹).val * u.a = 0
      rw [hua, mul_zero]
    · change φ u.x⁻¹ = 1
      rw [map_inv, hux, inv_one]

private theorem mem_CSub_comm {p : ℕ} [Fact (Nat.Prime p)] {G : Type} [CommGroup G]
    {φ : G →* (ZMod p)ˣ} {u : SD p G φ} (hu : u ∈ CSub p G φ) (v : SD p G φ) :
    u * v = v * u := by
  rcases hu with ⟨hua, hux⟩
  apply SD.ext
  · change u.a + (φ u.x).val * v.a = v.a + (φ v.x).val * u.a
    rw [hua, hux, Units.val_one, one_mul, zero_add, mul_zero, add_zero]
  · exact mul_comm u.x v.x

private theorem normal_of_le_CSub {p : ℕ} [Fact (Nat.Prime p)] {G : Type} [CommGroup G]
    {φ : G →* (ZMod p)ˣ} {L : Subgroup (SD p G φ)} (hL : L ≤ CSub p G φ) : L.Normal := by
  refine ⟨fun l hl v => ?_⟩
  have hc := mem_CSub_comm (hL hl) v
  rwa [← hc, mul_inv_cancel_right]

private theorem normal_of_PSub_le {p : ℕ} [Fact (Nat.Prime p)] {G : Type} [CommGroup G]
    {φ : G →* (ZMod p)ˣ} {L : Subgroup (SD p G φ)} (hPL : PSub p G φ ≤ L) : L.Normal := by
  refine ⟨fun l hl v => ?_⟩
  have hmemP : (v * l * v⁻¹) * l⁻¹ ∈ PSub p G φ := by
    change ((v * l * v⁻¹) * l⁻¹).x = 1
    change v.x * l.x * v.x⁻¹ * l.x⁻¹ = 1
    rw [mul_comm v.x l.x, mul_inv_cancel_right, mul_inv_cancel]
  have hmemL : (v * l * v⁻¹) * l⁻¹ ∈ L := hPL hmemP
  have hprod := L.mul_mem hmemL hl
  rwa [inv_mul_cancel_right] at hprod

private theorem card_CSub_eq {p : ℕ} [Fact (Nat.Prime p)] {G : Type} [CommGroup G]
    {φ : G →* (ZMod p)ˣ} : Nat.card (CSub p G φ) = Nat.card φ.ker := by
  let e : CSub p G φ ≃ φ.ker :=
    { toFun := fun u => ⟨u.1.x, u.2.2⟩
      invFun := fun x => ⟨⟨0, x.1⟩, ⟨rfl, x.2⟩⟩
      left_inv := fun ⟨⟨a, x⟩, ha, _⟩ => by
        dsimp at ha
        subst ha
        rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  exact Nat.card_congr e

private theorem card_CSub_dvd_card_G {p : ℕ} [Fact (Nat.Prime p)] {G : Type} [CommGroup G]
    [Finite G] {φ : G →* (ZMod p)ˣ} : Nat.card (CSub p G φ) ∣ Nat.card G := by
  rw [card_CSub_eq]
  exact Subgroup.card_subgroup_dvd_card φ.ker

private theorem card_CSub_lt_card_G {p : ℕ} [Fact (Nat.Prime p)] {G : Type} [CommGroup G]
    [Finite G] {φ : G →* (ZMod p)ˣ} (hφ : ∃ g : G, φ g ≠ 1) :
    Nat.card (CSub p G φ) < Nat.card G := by
  rw [card_CSub_eq]
  have hle : Nat.card φ.ker ≤ Nat.card G :=
    Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card φ.ker)
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  · have htop : φ.ker = ⊤ := Subgroup.eq_top_of_card_eq φ.ker heq
    obtain ⟨g, hg⟩ := hφ
    have hmem : g ∈ φ.ker := htop.symm ▸ Subgroup.mem_top g
    exact (hg hmem).elim

private theorem pow_SD_of_phi_eq_one {p : ℕ} [Fact (Nat.Prime p)] {G : Type} [CommGroup G]
    {φ : G →* (ZMod p)ˣ} {u : SD p G φ} (hu : φ u.x = 1) :
    ∀ k : ℕ, (u ^ k).a = (k : ZMod p) * u.a ∧ (u ^ k).x = u.x ^ k := by
  intro k
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · rw [pow_zero]
      change (0 : ZMod p) = (0 : ℕ) * u.a
      simp
    · rw [pow_zero, pow_zero]
      rfl
  | succ k ih =>
    rcases ih with ⟨iha, ihx⟩
    rw [pow_succ, pow_succ]
    refine ⟨?_, ?_⟩
    · change (u ^ k).a + (φ (u ^ k).x).val * u.a = ((k + 1 : ℕ) : ZMod p) * u.a
      have hφk : φ (u ^ k).x = 1 := by
        rw [ihx, map_pow, hu, one_pow]
      rw [iha, hφk, Units.val_one, one_mul, Nat.cast_add, Nat.cast_one]
      ring
    · change (u ^ k).x * u.x = u.x ^ k * u.x
      rw [ihx]

private theorem step_of_PSub_le {p : ℕ} [hp : Fact (Nat.Prime p)] {G : Type} [CommGroup G]
    [Finite G] (hpG : ¬ (p ∣ Nat.card G)) {φ : G →* (ZMod p)ˣ}
    {L M : Subgroup (SD p G φ)} (hPM : PSub p G φ ≤ M) (hLM : L ≤ M)
    (hN : (L.subgroupOf M).Normal) : PSub p G φ ≤ L ∨ L ≤ CSub p G φ := by
  let J : Subgroup (PSub p G φ) := L.subgroupOf (PSub p G φ)
  have hdvd : Nat.card J ∣ p := by
    have h := Subgroup.card_subgroup_dvd_card J
    rwa [card_PSub] at h
  rcases (Nat.dvd_prime hp.out).mp hdvd with hJ1 | hJp
  · right
    have hJbot : J = ⊥ := Subgroup.eq_bot_of_card_eq J hJ1
    have htriv : ∀ w : SD p G φ, w ∈ L → w ∈ PSub p G φ → w = 1 := by
      intro w hwL hwP
      have hmem : (⟨w, hwP⟩ : PSub p G φ) ∈ J := hwL
      rw [hJbot, Subgroup.mem_bot] at hmem
      exact congrArg Subtype.val hmem
    intro u huL
    let e₁ : SD p G φ := ⟨1, 1⟩
    have he₁P : e₁ ∈ PSub p G φ := rfl
    have he₁M : e₁ ∈ M := hPM he₁P
    have huM : u ∈ M := hLM huL
    have hconj_sub : (⟨e₁, he₁M⟩ : M) * ⟨u, huM⟩ * (⟨e₁, he₁M⟩ : M)⁻¹ ∈ L.subgroupOf M :=
      hN.conj_mem ⟨u, huM⟩ huL ⟨e₁, he₁M⟩
    have hconjL : e₁ * u * e₁⁻¹ ∈ L := hconj_sub
    have hwL : (e₁ * u * e₁⁻¹) * u⁻¹ ∈ L := L.mul_mem hconjL (L.inv_mem huL)
    have hwP : (e₁ * u * e₁⁻¹) * u⁻¹ ∈ PSub p G φ := by
      change ((e₁ * u * e₁⁻¹) * u⁻¹).x = 1
      change (1 * u.x * 1⁻¹) * u.x⁻¹ = 1
      simp
    have hw1 : (e₁ * u * e₁⁻¹) * u⁻¹ = 1 := htriv _ hwL hwP
    have hφx : φ u.x = 1 := by
      have ha0 : ((e₁ * u * e₁⁻¹) * u⁻¹).a = 0 := congrArg SD.a hw1
      have hcalc : ((e₁ * u * e₁⁻¹) * u⁻¹).a = 1 - (φ u.x).val := by
        change ((1 + (φ 1).val * u.a) + (φ (1 * u.x)).val * (-(φ (1 : G)⁻¹).val * 1)) +
          (φ (1 * u.x * (1 : G)⁻¹)).val * (-(φ u.x⁻¹).val * u.a) = 1 - (φ u.x).val
        have hunit : (φ u.x).val * (φ u.x⁻¹).val = 1 := by
          rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
        simp only [one_mul, inv_one, mul_one, map_one, Units.val_one]
        calc
          1 + u.a + (φ u.x).val * (-1) + (φ u.x).val * (-(φ u.x⁻¹).val * u.a)
              = 1 - (φ u.x).val + u.a - ((φ u.x).val * (φ u.x⁻¹).val) * u.a := by ring
          _ = 1 - (φ u.x).val := by rw [hunit]; ring
      rw [hcalc] at ha0
      apply Units.ext
      exact (sub_eq_zero.mp ha0).symm
    have hpow := pow_SD_of_phi_eq_one hφx (Nat.card G)
    have hukL : u ^ Nat.card G ∈ L := L.pow_mem huL (Nat.card G)
    have hukP : u ^ Nat.card G ∈ PSub p G φ := by
      change (u ^ Nat.card G).x = 1
      rw [hpow.2]
      exact pow_card_eq_one'
    have huk1 : u ^ Nat.card G = 1 := htriv _ hukL hukP
    have hua : u.a = 0 := by
      have ha0 : (u ^ Nat.card G).a = 0 := congrArg SD.a huk1
      rw [hpow.1] at ha0
      have hcard_ne : ((Nat.card G : ℕ) : ZMod p) ≠ 0 := by
        intro h0
        exact hpG ((ZMod.natCast_eq_zero_iff (Nat.card G) p).mp h0)
      exact (mul_eq_zero.mp ha0).resolve_left hcard_ne
    exact ⟨hua, hφx⟩
  · left
    have hJtop : J = ⊤ := Subgroup.eq_top_of_card_eq J (by rw [card_PSub]; exact hJp)
    intro u huP
    have hmem : (⟨u, huP⟩ : PSub p G φ) ∈ J := hJtop.symm ▸ Subgroup.mem_top _
    exact hmem

private theorem subnormal_dichotomy {p : ℕ} [Fact (Nat.Prime p)] {G : Type} [CommGroup G]
    [Finite G] (hpG : ¬ (p ∣ Nat.card G)) {φ : G →* (ZMod p)ˣ}
    {H : Subgroup (SD p G φ)} (hH : H.IsSubnormal) :
    PSub p G φ ≤ H ∨ H ≤ CSub p G φ := by
  induction hH with
  | top => exact Or.inl le_top
  | step L M hLM _ hN ih =>
    rcases ih with hPM | hMC
    · exact step_of_PSub_le hpG hPM hLM hN
    · exact Or.inr (le_trans hLM hMC)

private theorem isTGroup_SD {p : ℕ} [Fact (Nat.Prime p)] {G : Type} [CommGroup G]
    [Finite G] (hpG : ¬ (p ∣ Nat.card G)) {φ : G →* (ZMod p)ˣ} :
    IsTGroup (SD p G φ) := by
  intro H hH
  rcases subnormal_dichotomy hpG hH with hP | hC
  · exact normal_of_PSub_le hP
  · exact normal_of_le_CSub hC

private noncomputable def testFun (p : ℕ) : FinGrpFun := fun X _ _ =>
  if Nat.card X = 1 ∨ Nat.card X = p then 1 else 0

private theorem testFun_inSigma (p : ℕ) : InSigma (testFun p) := by
  constructor
  · intro X Y _ _ _ _ ⟨e⟩
    simp only [testFun, Nat.card_congr e.toEquiv]
  · intro X _ _ hsub
    have hcard := Nat.card_eq_one_iff_unique.mpr ⟨hsub, inferInstance⟩
    simp only [testFun, hcard, true_or, if_true]

theorem vanish_on_commGroup (f : FinGrpFun) (hf : InSigma f)
    (hc : ∀ g : FinGrpFun, InSigma g →
      ∀ (K : Type) [Group K] [Finite K], IsTGroup K → conv f g K = conv g f K)
    (G : Type) [CommGroup G] [Finite G] [Nontrivial G] : f G = 0 := by
  classical
  obtain ⟨p, hp, hpG, φ, hφ⟩ := exists_nontrivial_hom_zmod_units G
  have _ : Fact (Nat.Prime p) := hp
  have hTK : IsTGroup (SD p G φ) := isTGroup_SD hpG
  have hconv := hc (testFun p) (testFun_inSigma p) (SD p G φ) hTK
  let NormalK := { H : Subgroup (SD p G φ) // H.Normal }
  let _ : Fintype NormalK := Fintype.ofFinite _
  let bottom : NormalK := ⟨⊥, inferInstance⟩
  let middle : NormalK := ⟨PSub p G φ, inferInstance⟩
  let whole : NormalK := ⟨⊤, inferInstance⟩
  let a : NormalK → ℤ := fun H => f H.1 * quotVal (testFun p) (SD p G φ) H
  let b : NormalK → ℤ := fun H => testFun p H.1 * quotVal f (SD p G φ) H
  change (∑ᶠ H, a H) = ∑ᶠ H, b H at hconv
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype] at hconv
  have hcardG_gt1 : 1 < Nat.card G := Finite.one_lt_card
  have hp_gt1 : 1 < p := hp.out.one_lt
  have ha_eq_zero : ∀ H : NormalK, H ≠ whole → a H = 0 := by
    intro H hne
    have hlag := H.1.card_eq_card_quotient_mul_card_subgroup
    rw [card_SD] at hlag
    have hq_ne1 : Nat.card (SD p G φ ⧸ H.1) ≠ 1 := by
      intro hq1
      rw [hq1, one_mul] at hlag
      have htop : H.1 = ⊤ := Subgroup.eq_top_of_card_eq H.1 (by rw [card_SD]; exact hlag.symm)
      exact hne (Subtype.ext htop)
    have hq_nep : Nat.card (SD p G φ ⧸ H.1) ≠ p := by
      intro hqp
      rw [hqp] at hlag
      have hcardH : Nat.card H.1 = Nat.card G :=
        Nat.eq_of_mul_eq_mul_left hp.out.pos hlag.symm
      rcases subnormal_dichotomy hpG H.2.isSubnormal with hPH | hHC
      · have hdvd : Nat.card (PSub p G φ) ∣ Nat.card H.1 := Subgroup.card_dvd_of_le hPH
        rw [card_PSub, hcardH] at hdvd
        exact hpG hdvd
      · have hdvd : Nat.card H.1 ∣ Nat.card (CSub p G φ) := Subgroup.card_dvd_of_le hHC
        have hle : Nat.card H.1 ≤ Nat.card (CSub p G φ) := Nat.le_of_dvd Nat.card_pos hdvd
        have hlt := card_CSub_lt_card_G hφ
        omega
    have ht0 : quotVal (testFun p) (SD p G φ) H = 0 := by
      dsimp [quotVal, testFun]
      rw [if_neg]
      rintro (h1 | hp')
      · exact hq_ne1 h1
      · exact hq_nep hp'
    simp only [a, ht0, mul_zero]
  have hsum_a : ∑ H : NormalK, a H = a whole :=
    Finset.sum_eq_single whole (fun H _ hne => ha_eq_zero H hne)
      (fun hnot => (hnot (Finset.mem_univ whole)).elim)
  have hbm_ne : bottom ≠ middle := by
    intro h
    have h' := congrArg (fun H : NormalK => Nat.card H.1) h
    change Nat.card (⊥ : Subgroup (SD p G φ)) = Nat.card (PSub p G φ) at h'
    rw [Subgroup.card_bot, card_PSub] at h'
    omega
  have hb_eq_zero : ∀ H : NormalK, H ≠ bottom → H ≠ middle → b H = 0 := by
    intro H hneb hnem
    have hc_ne1 : Nat.card H.1 ≠ 1 := by
      intro hc1
      have hbot : H.1 = ⊥ := Subgroup.eq_bot_of_card_eq H.1 hc1
      exact hneb (Subtype.ext hbot)
    have hc_nep : Nat.card H.1 ≠ p := by
      intro hcp
      rcases subnormal_dichotomy hpG H.2.isSubnormal with hPH | hHC
      · have heqP : PSub p G φ = H.1 :=
          Subgroup.eq_of_le_of_card_ge hPH (by rw [card_PSub, hcp])
        exact hnem (Subtype.ext heqP.symm)
      · have hdvd1 : Nat.card H.1 ∣ Nat.card (CSub p G φ) := Subgroup.card_dvd_of_le hHC
        have hdvd2 : Nat.card (CSub p G φ) ∣ Nat.card G := card_CSub_dvd_card_G
        have hdvdG : p ∣ Nat.card G := hcp ▸ dvd_trans hdvd1 hdvd2
        exact hpG hdvdG
    have ht0 : testFun p H.1 = 0 := by
      dsimp [testFun]
      rw [if_neg]
      rintro (h1 | hp')
      · exact hc_ne1 h1
      · exact hc_nep hp'
    simp only [b, ht0, zero_mul]
  have hsum_b : ∑ H : NormalK, b H = b bottom + b middle := by
    rw [← Finset.add_sum_erase Finset.univ b (Finset.mem_univ bottom)]
    have hmem_m : middle ∈ Finset.univ.erase bottom :=
      Finset.mem_erase.mpr ⟨hbm_ne.symm, Finset.mem_univ middle⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase bottom) b hmem_m]
    have hrest : ∑ H ∈ (Finset.univ.erase bottom).erase middle, b H = 0 := by
      apply Finset.sum_eq_zero
      intro H hH
      have hm1 : H ≠ middle := (Finset.mem_erase.mp hH).1
      have hm2 : H ≠ bottom := (Finset.mem_erase.mp (Finset.mem_erase.mp hH).2).1
      exact hb_eq_zero H hm2 hm1
    rw [hrest, add_zero]
  rw [hsum_a, hsum_b] at hconv
  have haw_bb : a whole = b bottom := by
    have hgb := (testFun_inSigma p).2 (⊥ : Subgroup (SD p G φ)) inferInstance
    have hfq := hf.1 _ _ ⟨QuotientGroup.quotientBot (G := SD p G φ)⟩
    have hgq := (testFun_inSigma p).2 (SD p G φ ⧸ (⊤ : Subgroup (SD p G φ)))
      QuotientGroup.subsingleton_quotient_top
    have hft := hf.1 _ _ ⟨Subgroup.topEquiv (G := SD p G φ)⟩
    simp only [a, b, bottom, whole, quotVal, hgb, hfq, hgq, hft, one_mul, mul_one]
  have hbm_zero : b middle = 0 := by omega
  have htestP : testFun p (PSub p G φ) = 1 := by
    dsimp [testFun]
    rw [card_PSub, if_pos (Or.inr rfl)]
  have hfqP : f (SD p G φ ⧸ PSub p G φ) = 0 := by
    dsimp [b, middle, quotVal] at hbm_zero
    rw [htestP, one_mul] at hbm_zero
    exact hbm_zero
  exact (hf.1 G (SD p G φ ⧸ PSub p G φ) ⟨(quotPSubEquiv p G φ).symm⟩).trans hfqP

end OMA.P_mo_334461_R1_H2

theorem OMA.solution : OMA.R_mo_334461_R1.H2 := by
  intro f hf hc G instGrp instFin hnt _ hcomm
  let _ : CommGroup G := { instGrp with mul_comm := hcomm }
  exact OMA.P_mo_334461_R1_H2.vanish_on_commGroup f hf hc G
