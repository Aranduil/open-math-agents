import OMAReductions.R_InverseGalois_inverse_galois_problem_R1_H2_R1_H2_R3_H1_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.PowerBasis

/-
Realization of prime regular wreath products `D ≀ᵣ M` over `ℚ` (`Nat.card D ≤ 100`).

Author: Xavier Butler (with AI research assistance).

Outline:
1. Group-theoretic reductions: `D ≃* Multiplicative (ZMod p)`, functoriality of
   `RegularWreathProduct`, and explicit Shapiro 2-cocycle splitting for regular left actions.
2. Elementary Schur prime-divisor lemma and integrality utilities.
3. Construction of a height-one prime ideal `v₀` of `𝓞 K'` with trivial `Gal(K'/ℚ)`-stabilizer.
4. CRT uniformizer `π` and `H`-equivariant Kummer element `α ∈ 𝓞 K'` with explicit valuations.
5. Elementary prime Capelli irreducibility and cyclic Kummer tower dimension `[L : K'] = p ^ |G|`.
6. Galois closure `L / ℚ`, coboundary rescaling of Kummer coordinates, abelian descent to `L₀`,
   and realization of `D ≀ᵣ M` as a quotient of `Gal(L₀ / ℚ)`.
-/

namespace OMA

open Polynomial IntermediateField NumberField

section WreathGroupTheory

/-- Any finite group of prime order `p` is isomorphic to `Multiplicative (ZMod p)`. -/
private noncomputable def mulEquivMultiplicativeZMod
    (D : Type*) [Group D] [Finite D] (hp : (Nat.card D).Prime) :
    Multiplicative (ZMod (Nat.card D)) ≃* D := by
  letI : Fact (Nat.card D).Prime := ⟨hp⟩
  have hcyc : IsCyclic D := isCyclic_of_prime_card rfl
  choose g hg using hcyc.exists_generator
  have hord : orderOf g = Nat.card D :=
    orderOf_eq_card_of_forall_mem_zpowers hg
  have hpow : g ^ Nat.card D = 1 := by
    rw [← hord, pow_orderOf_eq_one]
  let f : Multiplicative (ZMod (Nat.card D)) →* D :=
    { toFun := fun x => g ^ (Multiplicative.toAdd x).val
      map_one' := by simp
      map_mul' := fun x y => by
        change g ^ (Multiplicative.toAdd x + Multiplicative.toAdd y).val =
          g ^ (Multiplicative.toAdd x).val * g ^ (Multiplicative.toAdd y).val
        rw [← pow_add, ZMod.val_add]
        conv_rhs =>
          rw [← Nat.mod_add_div ((Multiplicative.toAdd x).val +
            (Multiplicative.toAdd y).val) (Nat.card D), pow_add, pow_mul, hpow, one_pow, mul_one] }
  have hinj : Function.Injective f := by
    intro x y hxy
    have hmod : (Multiplicative.toAdd x).val ≡ (Multiplicative.toAdd y).val [MOD orderOf g] :=
      pow_eq_pow_iff_modEq.mp hxy
    rw [hord] at hmod
    have hval : (Multiplicative.toAdd x).val = (Multiplicative.toAdd y).val := by
      rw [Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt _), Nat.mod_eq_of_lt (ZMod.val_lt _)] at hmod
      exact hmod
    exact Multiplicative.toAdd.injective (ZMod.val_injective _ hval)
  letI : Fintype D := Fintype.ofFinite D
  have hcard : Fintype.card (Multiplicative (ZMod (Nat.card D))) = Fintype.card D := by
    rw [Fintype.card_of_bijective Multiplicative.toAdd.bijective, ZMod.card,
      Nat.card_eq_fintype_card]
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩
  exact MulEquiv.ofBijective f hbij

/-- Functoriality of `RegularWreathProduct` in the base group `D`. -/
private def wreathMapLeft {D₁ D₂ Q : Type*} [Group D₁] [Group D₂] [Group Q]
    (e : D₁ ≃* D₂) : RegularWreathProduct D₁ Q ≃* RegularWreathProduct D₂ Q where
  toFun a := ⟨fun x => e (a.left x), a.right⟩
  invFun a := ⟨fun x => e.symm (a.left x), a.right⟩
  left_inv a := by ext x <;> simp
  right_inv a := by ext x <;> simp
  map_mul' a b := by
    ext x
    · change e (a.left x * b.left (a.right⁻¹ * x)) = e (a.left x) * e (b.left (a.right⁻¹ * x))
      exact map_mul e _ _
    · rfl

/-- For an abelian base group `D`, a surjective homomorphism `π : G →* M` between finite groups
induces a surjective homomorphism `D ≀ᵣ G →* D ≀ᵣ M` by multiplying fibers. -/
private noncomputable def wreathSurjRight {D G M : Type*}
    [CommGroup D] [Group G] [Group M] [Finite G] [Finite M]
    (π : G →* M) (hπ : Function.Surjective π) :
    { φ : RegularWreathProduct D G →* RegularWreathProduct D M // Function.Surjective φ } := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  letI : Fintype M := Fintype.ofFinite M
  let φ : RegularWreathProduct D G →* RegularWreathProduct D M :=
    { toFun := fun a =>
        ⟨fun m => ∏ x ∈ Finset.univ.filter (fun x : G => π x = m), a.left x, π a.right⟩
      map_one' := by
        ext m
        · change ∏ _x ∈ Finset.univ.filter (fun x : G => π x = m), (1 : D) = 1
          exact Finset.prod_const_one
        · exact map_one π
      map_mul' := fun a b => by
        ext m
        · change ∏ x ∈ Finset.univ.filter (fun x : G => π x = m),
              (a.left x * b.left (a.right⁻¹ * x)) =
            (∏ x ∈ Finset.univ.filter (fun x : G => π x = m), a.left x) *
            (∏ y ∈ Finset.univ.filter (fun y : G => π y = (π a.right)⁻¹ * m), b.left y)
          rw [Finset.prod_mul_distrib]
          congr 1
          refine Finset.prod_bij (fun x _ => a.right⁻¹ * x) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            rw [map_mul, map_inv, hx]
          · intro x₁ _ x₂ _ h
            exact mul_left_cancel h
          · intro y hy
            refine ⟨a.right * y, ?_, inv_mul_cancel_left a.right y⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
            rw [map_mul, hy, mul_inv_cancel_left]
        · exact map_mul π a.right b.right }
  refine ⟨φ, ?_⟩
  choose s hs using hπ
  intro ⟨f, m⟩
  refine ⟨⟨fun x => if x = s (π x) then f (π x) else 1, s m⟩, ?_⟩
  ext m'
  · change ∏ x ∈ Finset.univ.filter (fun x : G => π x = m'),
      (if x = s (π x) then f (π x) else 1) = f m'
    rw [Finset.prod_eq_single (s m')]
    · simp [hs m']
    · intro x hx hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp [hx, hne]
    · intro hnot
      exfalso
      apply hnot
      simp [hs m']
  · exact hs m

/-- Explicit Shapiro splitting (`H²(G, Coind₁^G A) = 0`): any group extension of `G` by
`G → A` (`A` abelian) with regular left conjugation action splits as `A ≀ᵣ G`. -/
private noncomputable def shapiroSplitting {Γ G A : Type*}
    [Group Γ] [Group G] [CommGroup A]
    (π : Γ →* G) (hπ : Function.Surjective π)
    (ι : (G → A) →* Γ) (hι : Function.Injective ι)
    (hker : ∀ γ : Γ, π γ = 1 ↔ γ ∈ ι.range)
    (hconj : ∀ (γ : Γ) (a : G → A),
      γ * ι a * γ⁻¹ = ι (fun x => a ((π γ)⁻¹ * x))) :
    Γ ≃* RegularWreathProduct A G := by
  choose t ht using hπ
  have hmem : ∀ g h : G, t g * t h * (t (g * h))⁻¹ ∈ ι.range := by
    intro g h
    rw [← hker, map_mul, map_mul, map_inv, ht, ht, ht, mul_inv_cancel]
  choose ω hω using fun g h => hmem g h
  have hcocycle : ∀ g h k x : G,
      ω g h x * ω (g * h) k x = ω h k (g⁻¹ * x) * ω g (h * k) x := by
    intro g h k x
    have h1 : ι (ω g h) * t (g * h) = t g * t h := by
      rw [hω g h, inv_mul_cancel_right]
    have h2 : ι (ω (g * h) k) * t (g * h * k) = t (g * h) * t k := by
      rw [hω (g * h) k, inv_mul_cancel_right]
    have h3 : ι (ω h k) * t (h * k) = t h * t k := by
      rw [hω h k, inv_mul_cancel_right]
    have h4 : ι (ω g (h * k)) * t (g * (h * k)) = t g * t (h * k) := by
      rw [hω g (h * k), inv_mul_cancel_right]
    have hlhs : (t g * t h) * t k =
        ι (ω g h * ω (g * h) k) * t (g * h * k) := by
      rw [← h1, mul_assoc, ← h2, ← mul_assoc, map_mul]
    have hrhs : t g * (t h * t k) =
        ι ((fun y => ω h k (g⁻¹ * y)) * ω g (h * k)) * t (g * (h * k)) := by
      rw [← h3, ← mul_assoc]
      have htg : t g * ι (ω h k) = ι (fun y => ω h k (g⁻¹ * y)) * t g := by
        have hc := hconj (t g) (ω h k)
        rw [ht g] at hc
        calc t g * ι (ω h k) = t g * ι (ω h k) * (t g)⁻¹ * t g := by rw [inv_mul_cancel_right]
          _ = ι (fun y => ω h k (g⁻¹ * y)) * t g := by rw [hc]
      rw [htg, mul_assoc, ← h4, ← mul_assoc, map_mul]
    rw [mul_assoc (t g), hrhs, ← mul_assoc g h k] at hlhs
    have heq := hι (mul_right_cancel hlhs)
    exact (congrFun heq x).symm
  let c : G → (G → A) := fun g x => ω x⁻¹ g 1
  let t' : G →* Γ :=
    { toFun := fun g => (ι (c g))⁻¹ * t g
      map_one' := by
        have h1 : ∀ x : G, ω x⁻¹ 1 1 = ω 1 1 x := by
          intro x
          have hc := hcocycle x⁻¹ 1 1 1
          simp only [mul_one, inv_inv] at hc
          exact mul_right_cancel hc
        have hce : c 1 = ω 1 1 := funext h1
        have ht1 : t 1 = ι (ω 1 1) := by
          have := hω 1 1
          simp only [mul_one, mul_inv_cancel_right] at this
          exact this.symm
        rw [hce, ht1, inv_mul_cancel]
      map_mul' := fun g h => by
        have htg : t g * (ι (c h))⁻¹ = ι (fun x => (c h (g⁻¹ * x))⁻¹) * t g := by
          have hc := hconj (t g) (c h)⁻¹
          rw [ht g, map_inv] at hc
          calc t g * (ι (c h))⁻¹ = t g * (ι (c h))⁻¹ * (t g)⁻¹ * t g := by
                rw [inv_mul_cancel_right]
            _ = ι (fun x => (c h (g⁻¹ * x))⁻¹) * t g := by rw [hc]; rfl
        have hprod : (ι (c g))⁻¹ * t g * ((ι (c h))⁻¹ * t h) =
            ι (fun x => (c g x)⁻¹ * (c h (g⁻¹ * x))⁻¹ * ω g h x) * t (g * h) := by
          have h1 : t g * t h = ι (ω g h) * t (g * h) := by
            rw [hω g h, inv_mul_cancel_right]
          calc (ι (c g))⁻¹ * t g * ((ι (c h))⁻¹ * t h)
              = (ι (c g))⁻¹ * (t g * (ι (c h))⁻¹) * t h := by simp [mul_assoc]
            _ = (ι (c g))⁻¹ * (ι (fun x => (c h (g⁻¹ * x))⁻¹) * t g) * t h := by rw [htg]
            _ = (ι (c g))⁻¹ * ι (fun x => (c h (g⁻¹ * x))⁻¹) * (t g * t h) := by simp [mul_assoc]
            _ = (ι (c g))⁻¹ * ι (fun x => (c h (g⁻¹ * x))⁻¹) * (ι (ω g h) * t (g * h)) := by
                rw [h1]
            _ = ι ((c g)⁻¹ * (fun x => (c h (g⁻¹ * x))⁻¹) * ω g h) * t (g * h) := by
                simp [mul_assoc, map_mul, map_inv]
            _ = ι (fun x => (c g x)⁻¹ * (c h (g⁻¹ * x))⁻¹ * ω g h x) * t (g * h) := rfl
        rw [hprod]
        congr 1
        rw [← map_inv]
        congr 1
        funext x
        have hc := hcocycle x⁻¹ g h 1
        simp only [inv_inv, mul_one] at hc
        have hinv : (g⁻¹ * x)⁻¹ = x⁻¹ * g := by simp [mul_inv_rev]
        change (ω x⁻¹ (g * h) 1)⁻¹ = (ω x⁻¹ g 1)⁻¹ * (ω (g⁻¹ * x)⁻¹ h 1)⁻¹ * ω g h x
        rw [hinv]
        symm
        apply eq_inv_of_mul_eq_one_right
        calc ω x⁻¹ (g * h) 1 * ((ω x⁻¹ g 1)⁻¹ * (ω (x⁻¹ * g) h 1)⁻¹ * ω g h x)
            = (ω g h x * ω x⁻¹ (g * h) 1) * ((ω x⁻¹ g 1)⁻¹ * (ω (x⁻¹ * g) h 1)⁻¹) := by
              ac_rfl
          _ = (ω x⁻¹ g 1 * ω (x⁻¹ * g) h 1) * ((ω x⁻¹ g 1)⁻¹ * (ω (x⁻¹ * g) h 1)⁻¹) := by
              rw [hc]
          _ = 1 := by
              rw [mul_assoc, mul_left_comm (ω (x⁻¹ * g) h 1), mul_inv_cancel, mul_one,
                mul_inv_cancel] }
  have ht' : ∀ g : G, π (t' g) = g := by
    intro g
    change π ((ι (c g))⁻¹ * t g) = g
    have hci : π (ι (c g)) = 1 := (hker (ι (c g))).mpr ⟨c g, rfl⟩
    rw [map_mul, map_inv, hci, inv_one, one_mul, ht g]
  let Φ : RegularWreathProduct A G →* Γ :=
    { toFun := fun a => ι a.left * t' a.right
      map_one' := by
        change ι 1 * t' 1 = 1
        rw [map_one, map_one, one_mul]
      map_mul' := fun a b => by
        change ι (a.left * fun x => b.left (a.right⁻¹ * x)) * t' (a.right * b.right) =
          ι a.left * t' a.right * (ι b.left * t' b.right)
        have hcomm : t' a.right * ι b.left = ι (fun x => b.left (a.right⁻¹ * x)) * t' a.right := by
          have hc := hconj (t' a.right) b.left
          rw [ht' a.right] at hc
          calc t' a.right * ι b.left = t' a.right * ι b.left * (t' a.right)⁻¹ * t' a.right := by
                rw [inv_mul_cancel_right]
            _ = ι (fun x => b.left (a.right⁻¹ * x)) * t' a.right := by rw [hc]
        calc ι (a.left * fun x => b.left (a.right⁻¹ * x)) * t' (a.right * b.right)
            = ι a.left * (ι (fun x => b.left (a.right⁻¹ * x)) * t' a.right) * t' b.right := by
                rw [map_mul, map_mul]; simp [mul_assoc]
          _ = ι a.left * (t' a.right * ι b.left) * t' b.right := by rw [← hcomm]
          _ = ι a.left * t' a.right * (ι b.left * t' b.right) := by simp [mul_assoc] }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_one]
    intro a ha
    have hπa : π (Φ a) = a.right := by
      change π (ι a.left * t' a.right) = a.right
      rw [map_mul, (hker (ι a.left)).mpr ⟨a.left, rfl⟩, one_mul, ht']
    have hright : a.right = 1 := by rw [← hπa, ha, map_one]
    have hleft : a.left = 1 := by
      have : ι a.left = 1 := by
        change ι a.left * t' a.right = 1 at ha
        rw [hright, map_one, mul_one] at ha
        exact ha
      exact hι (this.trans (map_one ι).symm)
    ext x
    · rw [hleft]; rfl
    · exact hright
  have hΦ_surj : Function.Surjective Φ := by
    intro γ
    have hm : γ * (t' (π γ))⁻¹ ∈ ι.range := by
      rw [← hker, map_mul, map_inv, ht', mul_inv_cancel]
    obtain ⟨a, ha⟩ := hm
    refine ⟨⟨a, π γ⟩, ?_⟩
    change ι a * t' (π γ) = γ
    rw [ha, inv_mul_cancel_right]
  exact (MulEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩).symm

/-- A group `E` with central subgroup `N` and cyclic quotient `E / N` is commutative. -/
private lemma comm_of_central_cyclic_quotient {Γ : Type*} [Group Γ]
    (E N : Subgroup Γ) (hNE : N ≤ E)
    (hcent : ∀ x ∈ E, ∀ n ∈ N, x * n = n * x)
    (hgen : ∃ γ ∈ E, ∀ x ∈ E, ∃ (k : ℤ) (n : Γ), n ∈ N ∧ x = γ ^ k * n) :
    ∀ x ∈ E, ∀ y ∈ E, x * y = y * x := by
  obtain ⟨γ, hγE, hγ⟩ := hgen
  intro x hx y hy
  obtain ⟨k₁, n₁, hn₁, rfl⟩ := hγ x hx
  obtain ⟨k₂, n₂, hn₂, rfl⟩ := hγ y hy
  have hγk₁ : γ ^ k₁ ∈ E := E.zpow_mem hγE k₁
  have hγk₂ : γ ^ k₂ ∈ E := E.zpow_mem hγE k₂
  have h1 : γ ^ k₁ * n₁ * (γ ^ k₂ * n₂) = γ ^ k₁ * γ ^ k₂ * (n₁ * n₂) := by
    rw [mul_assoc, ← mul_assoc n₁, ← hcent _ hγk₂ _ hn₁, mul_assoc, mul_assoc]
  have h2 : γ ^ k₂ * n₂ * (γ ^ k₁ * n₁) = γ ^ k₂ * γ ^ k₁ * (n₂ * n₁) := by
    rw [mul_assoc, ← mul_assoc n₂, ← hcent _ hγk₁ _ hn₂, mul_assoc, mul_assoc]
  rw [h1, h2, ← zpow_add, ← zpow_add, add_comm k₁ k₂, hcent _ (hNE hn₁) _ hn₂]

/-- In a normal abelian subgroup `E ⊴ Γ` containing `N` of finite order `m`, if `Nat.Coprime r m`
and every `r`-th power in `E` lies in `N`, then `{x ∈ E | x ^ r = 1}` is a normal complement
to `N` in `E`. -/
private lemma coprime_torsion_complement {Γ : Type*} [Group Γ]
    (E N : Subgroup Γ) [Subgroup.Normal E]
    (hNE : N ≤ E)
    (hcomm : ∀ x ∈ E, ∀ y ∈ E, x * y = y * x)
    (r m : ℕ) [Finite N] (hm : Nat.card N = m) (hcop : Nat.Coprime r m)
    (hpow : ∀ x ∈ E, x ^ r ∈ N) :
    ∃ (R : Subgroup Γ), R.Normal ∧ R ≤ E ∧ R ⊓ N = ⊥ ∧
      ∀ x ∈ E, ∃ a ∈ R, ∃ b ∈ N, x = a * b := by
  let _ : Fintype N := Fintype.ofFinite N
  have hcard_eq : Fintype.card N = m := by rwa [← Nat.card_eq_fintype_card]
  have hm_pos : 0 < m := hcard_eq ▸ Fintype.card_pos
  let R : Subgroup Γ :=
    { carrier := {x : Γ | x ∈ E ∧ x ^ r = 1}
      mul_mem' := fun {a b} ha hb => by
        refine ⟨E.mul_mem ha.1 hb.1, ?_⟩
        rw [(Commute.eq (hcomm a ha.1 b hb.1) |> fun h => Commute.mul_pow h r), ha.2, hb.2,
          one_mul]
      one_mem' := ⟨E.one_mem, one_pow r⟩
      inv_mem' := fun {a} ha => ⟨E.inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩ }
  have hR_norm : R.Normal := by
    refine ⟨fun x hx g => ?_⟩
    refine ⟨Subgroup.Normal.conj_mem ‹Subgroup.Normal E› x hx.1 g, ?_⟩
    rw [conj_pow, hx.2, mul_one, mul_inv_cancel]
  have hR_le : R ≤ E := fun _ hx => hx.1
  have hR_inf : R ⊓ N = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxR, hxN⟩
    rw [Subgroup.mem_bot]
    have hxm : x ^ m = 1 := by
      have h1 : (⟨x, hxN⟩ : N) ^ Fintype.card N = 1 := pow_card_eq_one
      rw [hcard_eq] at h1
      exact congrArg Subtype.val h1
    have hxr : x ^ r = 1 := hxR.2
    have hord : orderOf x ∣ Nat.gcd r m := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hxr)
      (orderOf_dvd_of_pow_eq_one hxm)
    rw [hcop.gcd_eq_one, Nat.dvd_one] at hord
    exact orderOf_eq_one_iff.mp hord
  refine ⟨R, hR_norm, hR_le, hR_inf, ?_⟩
  intro x hx
  have hxrN : x ^ r ∈ N := hpow x hx
  have hbez : ∃ u : ℕ, (r * u) % m = 1 % m := by
    let _ : NeZero m := ⟨hm_pos.ne'⟩
    let u : ℕ := ((ZMod.unitOfCoprime r hcop)⁻¹ : (ZMod m)ˣ).val.val
    refine ⟨u, ?_⟩
    rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_mul, Nat.cast_one]
    have h1 : (r : ZMod m) = (ZMod.unitOfCoprime r hcop : ZMod m) := rfl
    have h2 : (u : ZMod m) = ((ZMod.unitOfCoprime r hcop)⁻¹ : (ZMod m)ˣ).val :=
      ZMod.natCast_zmod_val _
    rw [h1, h2]
    exact Units.mul_inv (ZMod.unitOfCoprime r hcop)
  obtain ⟨u, hu⟩ := hbez
  let b : Γ := (x ^ r) ^ u
  have hbN : b ∈ N := N.pow_mem hxrN u
  have hbr : b ^ r = x ^ r := by
    have hord : orderOf (x ^ r) ∣ m := by
      have h1 : (⟨x ^ r, hxrN⟩ : N) ^ Fintype.card N = 1 := pow_card_eq_one
      rw [hcard_eq] at h1
      exact orderOf_dvd_of_pow_eq_one (congrArg Subtype.val h1)
    have hmod : (r * u) ≡ 1 [MOD orderOf (x ^ r)] :=
      Nat.ModEq.of_dvd hord hu
    change ((x ^ r) ^ u) ^ r = x ^ r
    rw [← pow_mul, mul_comm u r]
    exact (pow_eq_pow_iff_modEq.mpr hmod).trans (pow_one _)
  refine ⟨x * b⁻¹, ?_, b, hbN, by rw [inv_mul_cancel_right]⟩
  refine ⟨E.mul_mem hx (E.inv_mem (hNE hbN)), ?_⟩
  have hcomm_xb : Commute x b⁻¹ := hcomm x hx b⁻¹ (E.inv_mem (hNE hbN))
  rw [hcomm_xb.mul_pow, inv_pow, hbr, mul_inv_cancel]

end WreathGroupTheory

section SchurAndIntegrality

/-- Elementary Schur prime-divisor lemma: for any polynomial `g ∈ ℤ[X]` of positive degree
with nonzero constant term and any nonzero `D₀ ∈ ℤ`, there exist `a ∈ ℤ` and a prime `q ∤ D₀`
such that `(q : ℤ) ∣ g.eval a`. -/
private lemma schur_prime_divisor (g : ℤ[X]) (hg_deg : 1 ≤ g.natDegree)
    (hg0 : g.coeff 0 ≠ 0) (D₀ : ℤ) (hD₀ : D₀ ≠ 0) :
    ∃ (a : ℤ) (q : ℕ), q.Prime ∧ (q : ℤ) ∣ g.eval a ∧ ¬ (q : ℤ) ∣ D₀ := by
  let c : ℤ := g.coeff 0
  have hc : c ≠ 0 := hg0
  have hcomp_ne : ∀ r : ℤ, g.comp (C (c * D₀) * X) - C r ≠ 0 := by
    intro r
    have hdeg1 : (C (c * D₀) * X : ℤ[X]).natDegree = 1 :=
      natDegree_C_mul_X _ (mul_ne_zero hc hD₀)
    have hdeg_comp : (g.comp (C (c * D₀) * X)).natDegree = g.natDegree := by
      rw [natDegree_comp, hdeg1, mul_one]
    have hne_deg : (g.comp (C (c * D₀) * X)).natDegree ≠ (C r : ℤ[X]).natDegree := by
      rw [hdeg_comp, natDegree_C]
      omega
    intro hzero
    exact hne_deg (congrArg Polynomial.natDegree (sub_eq_zero.mp hzero))
  let S : Finset ℤ :=
    (g.comp (C (c * D₀) * X) - C c).roots.toFinset ∪
    (g.comp (C (c * D₀) * X) - C 0).roots.toFinset ∪
    (g.comp (C (c * D₀) * X) - C (-c)).roots.toFinset
  obtain ⟨t, ht⟩ : ∃ t : ℤ, t ∉ S := Infinite.exists_notMem_finset S
  have hnot_eq : g.eval (t * c * D₀) ≠ c ∧ g.eval (t * c * D₀) ≠ 0 ∧
      g.eval (t * c * D₀) ≠ -c := by
    have hmem : ∀ r : ℤ, g.eval (t * c * D₀) = r →
        t ∈ (g.comp (C (c * D₀) * X) - C r).roots.toFinset := by
      intro r hr
      rw [Multiset.mem_toFinset, mem_roots (hcomp_ne r), IsRoot.def, eval_sub, eval_comp,
        eval_mul, eval_C, eval_X, eval_C]
      have hmul : c * D₀ * t = t * c * D₀ := by ring
      rw [hmul, hr, sub_self]
    refine ⟨fun h => ht ?_, fun h => ht ?_, fun h => ht ?_⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hmem c h))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hmem 0 h))
    · exact Finset.mem_union_right _ (hmem (-c) h)
  let M : ℤ := 1 + t * D₀ * g.divX.eval (t * c * D₀)
  have hgeval : g.eval (t * c * D₀) = c * M := by
    have hg_split : g = C c + X * g.divX := by
      simpa [c, add_comm] using (Polynomial.X_mul_divX_add g).symm
    conv_lhs => rw [hg_split]
    rw [eval_add, eval_C, eval_mul, eval_X]
    dsimp [M]
    ring
  have hM_ge : 2 ≤ M.natAbs := by
    have h1 : M ≠ 1 := fun h => hnot_eq.1 (by rw [hgeval, h, mul_one])
    have h0 : M ≠ 0 := fun h => hnot_eq.2.1 (by rw [hgeval, h, mul_zero])
    have hm1 : M ≠ -1 := fun h => hnot_eq.2.2 (by rw [hgeval, h, mul_neg_one])
    omega
  let q : ℕ := M.natAbs.minFac
  have hq_prime : q.Prime := Nat.minFac_prime (by omega)
  have hq_dvd_M : (q : ℤ) ∣ M :=
    Int.natCast_dvd.mpr (Nat.minFac_dvd M.natAbs)
  refine ⟨t * c * D₀, q, hq_prime, ?_, ?_⟩
  · rw [hgeval]
    exact dvd_mul_of_dvd_right hq_dvd_M c
  · intro hqD
    have hq_dvd_one : (q : ℤ) ∣ 1 := by
      have hsub : M - t * D₀ * g.divX.eval (t * c * D₀) = 1 := by dsimp [M]; ring
      rw [← hsub]
      exact dvd_sub hq_dvd_M (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hqD t) _)
    have hq1 : q ∣ 1 := Int.natCast_dvd_natCast.mp hq_dvd_one
    exact hq_prime.ne_one (Nat.dvd_one.mp hq1)

/-- Every nonzero element `Δ` of `𝓞 K'` divides some nonzero rational integer `D₀` in `𝓞 K'`. -/
private lemma exists_nonzero_int_multiple {K' : Type*} [Field K'] [NumberField K']
    (Δ : 𝓞 K') (hΔ : Δ ≠ 0) :
    ∃ D₀ : ℤ, D₀ ≠ 0 ∧ Δ ∣ (D₀ : 𝓞 K') := by
  obtain ⟨p, hp_monic, hp_eval⟩ := NumberField.RingOfIntegers.isIntegral Δ
  have hp_ne : p ≠ 0 := hp_monic.ne_zero
  suffices h : ∀ n : ℕ, ∀ f : ℤ[X], f.natDegree ≤ n → f ≠ 0 → aeval Δ f = 0 →
      ∃ D₀ : ℤ, D₀ ≠ 0 ∧ Δ ∣ (D₀ : 𝓞 K') by
    exact h p.natDegree p le_rfl hp_ne hp_eval
  intro n
  induction n with
  | zero =>
    intro f hdeg hf_ne hfev
    have hf_eq : f = C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hdeg)
    have hf0 : f.coeff 0 ≠ 0 := fun h0 => hf_ne (by rw [hf_eq, h0, map_zero])
    rw [hf_eq, aeval_C, eq_intCast] at hfev
    exact absurd (Int.cast_eq_zero.mp hfev) hf0
  | succ n ih =>
    intro f hdeg hf_ne hfev
    by_cases hf0 : f.coeff 0 = 0
    · have hf_split : f = X * f.divX := by
        have h1 := Polynomial.X_mul_divX_add f
        rw [hf0, map_zero, add_zero] at h1
        exact h1.symm
      have hdiv_ne : f.divX ≠ 0 := fun h0 => hf_ne (by rw [hf_split, h0, mul_zero])
      have hdiv_deg : f.divX.natDegree ≤ n := by
        have h1 : f.natDegree = f.divX.natDegree + 1 := by
          conv_lhs => rw [hf_split]
          exact natDegree_X_mul hdiv_ne
        omega
      have hdiv_ev : aeval Δ f.divX = 0 := by
        rw [hf_split, map_mul, aeval_X] at hfev
        exact (mul_eq_zero.mp hfev).resolve_left hΔ
      exact ih f.divX hdiv_deg hdiv_ne hdiv_ev
    · refine ⟨f.coeff 0, hf0, -aeval Δ f.divX, ?_⟩
      have hf_split : f = C (f.coeff 0) + X * f.divX := by
        simpa [add_comm] using (Polynomial.X_mul_divX_add f).symm
      have h1 : (f.coeff 0 : 𝓞 K') + Δ * aeval Δ f.divX = 0 := by
        have h2 := hfev
        rw [hf_split, map_add, aeval_C, eq_intCast, map_mul, aeval_X] at h2
        exact h2
      have h3 : (f.coeff 0 : 𝓞 K') = -(Δ * aeval Δ f.divX) := eq_neg_of_add_eq_zero_left h1
      rw [h3, mul_neg]

/-- If an algebraic integer `x ∈ 𝓞 K'` equals a rational number in `K'`, it is a rational integer. -/
private lemma int_of_rat_ringOfIntegers {K' : Type*} [Field K'] [NumberField K']
    (x : 𝓞 K') (r : ℚ) (hr : (x : K') = algebraMap ℚ K' r) :
    ∃ n : ℤ, x = (n : 𝓞 K') := by
  have hint_K' : IsIntegral ℤ (algebraMap ℚ K' r) := by
    rw [← hr]
    exact NumberField.RingOfIntegers.isIntegral_coe x
  have hint_Q : IsIntegral ℤ r := by
    obtain ⟨p, hp_monic, hp_eval⟩ := hint_K'
    refine ⟨p, hp_monic, ?_⟩
    have hcomp : (algebraMap ℚ K').comp (algebraMap ℤ ℚ) = algebraMap ℤ K' :=
      RingHom.ext_int _ _
    have hmap : algebraMap ℚ K' (Polynomial.eval₂ (algebraMap ℤ ℚ) r p) = 0 := by
      rw [Polynomial.hom_eval₂, hcomp]
      exact hp_eval
    exact (algebraMap ℚ K').injective (hmap.trans (map_zero _).symm)
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint_Q
  refine ⟨n, ?_⟩
  apply Subtype.ext
  change (x : K') = ((n : 𝓞 K') : K')
  rw [hr, ← hn]
  simp

end SchurAndIntegrality

section TrivialStabilizerAndKummerElement

/-- Restrict a `ℚ`-automorphism of `K'` to a ring automorphism of `𝓞 K'`. -/
private noncomputable def autToRingOfIntegers {K' : Type*} [Field K'] [NumberField K']
    (σ : K' ≃ₐ[ℚ] K') : 𝓞 K' ≃+* 𝓞 K' :=
  NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv

private lemma autToRingOfIntegers_coe {K' : Type*} [Field K'] [NumberField K']
    (σ : K' ≃ₐ[ℚ] K') (x : 𝓞 K') :
    ((autToRingOfIntegers σ x : 𝓞 K') : K') = σ (x : K') := rfl

private lemma autToRingOfIntegers_one {K' : Type*} [Field K'] [NumberField K']
    (x : 𝓞 K') : autToRingOfIntegers (1 : K' ≃ₐ[ℚ] K') x = x := by
  apply Subtype.ext
  exact autToRingOfIntegers_coe 1 x

private lemma autToRingOfIntegers_mul {K' : Type*} [Field K'] [NumberField K']
    (σ τ : K' ≃ₐ[ℚ] K') (x : 𝓞 K') :
    autToRingOfIntegers (σ * τ) x = autToRingOfIntegers σ (autToRingOfIntegers τ x) := by
  apply Subtype.ext
  exact autToRingOfIntegers_coe (σ * τ) x

/-- Action of `Gal(K'/ℚ)` on `HeightOneSpectrum (𝓞 K')`. -/
private noncomputable def actSpectrum {K' : Type*} [Field K'] [NumberField K']
    (σ : K' ≃ₐ[ℚ] K') (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K')) :
    IsDedekindDomain.HeightOneSpectrum (𝓞 K') where
  asIdeal := Ideal.map (autToRingOfIntegers σ) v.asIdeal
  isPrime := Ideal.map_isPrime_of_equiv (autToRingOfIntegers σ)
  ne_bot := by
    intro hbot
    apply v.ne_bot
    rw [eq_bot_iff]
    intro x hx
    have hmem : autToRingOfIntegers σ x ∈ Ideal.map (autToRingOfIntegers σ) v.asIdeal :=
      Ideal.mem_map_of_mem _ hx
    rw [hbot, Ideal.mem_bot] at hmem
    rw [Ideal.mem_bot]
    exact (autToRingOfIntegers σ).injective (hmem.trans (map_zero _).symm)

private lemma actSpectrum_one {K' : Type*} [Field K'] [NumberField K']
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K')) :
    actSpectrum (1 : K' ≃ₐ[ℚ] K') v = v := by
  ext x
  change x ∈ Ideal.map (autToRingOfIntegers 1) v.asIdeal ↔ x ∈ v.asIdeal
  rw [Ideal.mem_map_iff_of_surjective _ (autToRingOfIntegers 1).surjective]
  constructor
  · rintro ⟨y, hy, hyx⟩
    rw [autToRingOfIntegers_one] at hyx
    rwa [← hyx]
  · intro hx
    exact ⟨x, hx, autToRingOfIntegers_one x⟩

private lemma actSpectrum_mul {K' : Type*} [Field K'] [NumberField K']
    (σ τ : K' ≃ₐ[ℚ] K') (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K')) :
    actSpectrum (σ * τ) v = actSpectrum σ (actSpectrum τ v) := by
  ext x
  change x ∈ Ideal.map (autToRingOfIntegers (σ * τ)) v.asIdeal ↔
    x ∈ Ideal.map (autToRingOfIntegers σ) (Ideal.map (autToRingOfIntegers τ) v.asIdeal)
  rw [Ideal.mem_map_iff_of_surjective _ (autToRingOfIntegers (σ * τ)).surjective,
    Ideal.mem_map_iff_of_surjective _ (autToRingOfIntegers σ).surjective]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨autToRingOfIntegers τ y, Ideal.mem_map_of_mem _ hy, ?_⟩
    exact (autToRingOfIntegers_mul σ τ y).symm
  · rintro ⟨z, hz, rfl⟩
    rw [Ideal.mem_map_iff_of_surjective _ (autToRingOfIntegers τ).surjective] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    exact ⟨y, hy, autToRingOfIntegers_mul σ τ y⟩

private lemma actSpectrum_intValuation {K' : Type*} [Field K'] [NumberField K']
    (σ : K' ≃ₐ[ℚ] K') (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K')) (x : 𝓞 K') :
    (actSpectrum σ v).intValuation (autToRingOfIntegers σ x) = v.intValuation x := by
  by_cases hx : x = 0
  · subst hx
    simp
  have hsx : autToRingOfIntegers σ x ≠ 0 := by
    intro h
    exact hx ((autToRingOfIntegers σ).injective (h.trans (map_zero _).symm))
  have hmem_pow : ∀ n : ℕ, autToRingOfIntegers σ x ∈ (actSpectrum σ v).asIdeal ^ n ↔
      x ∈ v.asIdeal ^ n := by
    intro n
    change autToRingOfIntegers σ x ∈ (Ideal.map (autToRingOfIntegers σ) v.asIdeal) ^ n ↔
      x ∈ v.asIdeal ^ n
    rw [← Ideal.map_pow,
      Ideal.mem_map_iff_of_surjective _ (autToRingOfIntegers σ).surjective]
    exact ⟨fun ⟨y, hy, hyx⟩ => by rwa [← (autToRingOfIntegers σ).injective hyx],
      fun hx => ⟨x, hx, rfl⟩⟩
  have hle_iff : ∀ n : ℕ,
      (actSpectrum σ v).intValuation (autToRingOfIntegers σ x) ≤ WithZero.exp (-(n : ℤ)) ↔
      v.intValuation x ≤ WithZero.exp (-(n : ℤ)) := by
    intro n
    rw [IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_mem,
      IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_mem]
    exact hmem_pow n
  have hv1 : v.intValuation x ≠ 0 := v.intValuation_ne_zero x hx
  have hv2 : (actSpectrum σ v).intValuation (autToRingOfIntegers σ x) ≠ 0 :=
    (actSpectrum σ v).intValuation_ne_zero _ hsx
  obtain ⟨a, ha⟩ := WithZero.ne_zero_iff_exists.mp hv1
  obtain ⟨b, hb⟩ := WithZero.ne_zero_iff_exists.mp hv2
  have ha_le : (a : WithZero (Multiplicative ℤ)) ≤ 1 := by
    rw [ha]
    exact v.intValuation_le_one x
  have hb_le : (b : WithZero (Multiplicative ℤ)) ≤ 1 := by
    rw [hb]
    exact (actSpectrum σ v).intValuation_le_one _
  have ha_nonpos : Multiplicative.toAdd a ≤ 0 :=
    Multiplicative.toAdd_le.mpr (WithZero.coe_le_coe.mp ha_le)
  have hb_nonpos : Multiplicative.toAdd b ≤ 0 :=
    Multiplicative.toAdd_le.mpr (WithZero.coe_le_coe.mp hb_le)
  let na : ℕ := (-Multiplicative.toAdd a).toNat
  let nb : ℕ := (-Multiplicative.toAdd b).toNat
  have hna : (a : WithZero (Multiplicative ℤ)) = WithZero.exp (-(na : ℤ)) := by
    have h1 : -(na : ℤ) = Multiplicative.toAdd a := by dsimp [na]; omega
    rw [h1]
    rfl
  have hnb : (b : WithZero (Multiplicative ℤ)) = WithZero.exp (-(nb : ℤ)) := by
    have h1 : -(nb : ℤ) = Multiplicative.toAdd b := by dsimp [nb]; omega
    rw [h1]
    rfl
  rw [← ha, ← hb, hna, hnb]
  have hle1 : WithZero.exp (-(nb : ℤ)) ≤ WithZero.exp (-(na : ℤ)) := by
    rw [← hnb, hb, hle_iff na, ← ha, hna]
  have hle2 : WithZero.exp (-(na : ℤ)) ≤ WithZero.exp (-(nb : ℤ)) := by
    rw [← hna, ha, ← hle_iff nb, ← hb, hnb]
  exact le_antisymm hle1 hle2

private lemma actSpectrum_valuation {K' : Type*} [Field K'] [NumberField K']
    (σ : K' ≃ₐ[ℚ] K') (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K')) (y : K') :
    (actSpectrum σ v).valuation K' (σ y) = v.valuation K' y := by
  obtain ⟨r, s, _hs, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K') y
  have hsr : σ ((r : K') / (s : K')) =
      ((autToRingOfIntegers σ r : 𝓞 K') : K') / ((autToRingOfIntegers σ s : 𝓞 K') : K') := by
    rw [map_div₀, autToRingOfIntegers_coe, autToRingOfIntegers_coe]
  rw [hsr, map_div₀, map_div₀,
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
    actSpectrum_intValuation, actSpectrum_intValuation]

/-- If an automorphism `σ ∈ Gal(K'/ℚ)` fixes a primitive element `α₀`, then `σ = 1`. -/
private lemma aut_eq_one_of_fix_primitive {K' : Type*} [Field K'] [Algebra ℚ K']
    (α₀ : K') (hα₀ : IntermediateField.adjoin ℚ ({α₀} : Set K') = ⊤)
    (σ : K' ≃ₐ[ℚ] K') (hσ : σ α₀ = α₀) : σ = 1 := by
  let E : IntermediateField ℚ K' :=
    { carrier := {x : K' | σ x = x}
      mul_mem' := fun hx hy => by change σ (_ * _) = _; rw [map_mul, hx, hy]
      one_mem' := map_one σ
      add_mem' := fun hx hy => by change σ (_ + _) = _; rw [map_add, hx, hy]
      zero_mem' := map_zero σ
      algebraMap_mem' := fun q => σ.commutes q
      inv_mem' := fun _ hx => by change σ _⁻¹ = _; rw [map_inv₀, hx] }
  have hle : IntermediateField.adjoin ℚ ({α₀} : Set K') ≤ E := by
    rw [IntermediateField.adjoin_le_iff]
    intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    exact hσ
  rw [hα₀, top_le_iff] at hle
  ext x
  have hx : x ∈ E := hle ▸ IntermediateField.mem_top
  exact hx

/-- Every finite Galois number field `K' / ℚ` has a nonzero integral element `β ∈ 𝓞 K'`
fixed only by the identity automorphism of `K'`. -/
private lemma exists_integral_primitive (K' : Type*) [Field K'] [NumberField K']
    [IsGalois ℚ K'] :
    ∃ β : 𝓞 K', β ≠ 0 ∧ ∀ σ : K' ≃ₐ[ℚ] K', σ (β : K') = (β : K') → σ = 1 := by
  obtain ⟨α₀, hα₀⟩ := Field.exists_primitive_element ℚ K'
  obtain ⟨r, s, hs_mem, hrs⟩ := IsFractionRing.div_surjective (A := 𝓞 K') α₀
  have hs_ne : s ≠ 0 := nonZeroDivisors.ne_zero hs_mem
  obtain ⟨D_s, hDs_ne, t, ht⟩ := exists_nonzero_int_multiple s hs_ne
  have hDs_K' : ((D_s : ℤ) : K') ≠ 0 := by exact_mod_cast hDs_ne
  let β₀ : 𝓞 K' := r * t
  have hβ₀_eq : (β₀ : K') = ((D_s : ℤ) : K') * α₀ := by
    have hsK' : (s : K') ≠ 0 := NumberField.RingOfIntegers.coe_ne_zero_iff.mpr hs_ne
    have h1 : ((D_s : ℤ) : K') = (s : K') * (t : K') := by
      have := congrArg (algebraMap (𝓞 K') K') ht
      simpa using this
    rw [← hrs, h1]
    change (r : K') * (t : K') = (s : K') * (t : K') * ((r : K') / (s : K'))
    rw [mul_assoc, mul_left_comm (s : K'), mul_div_cancel₀ _ hsK', mul_comm]
  by_cases h0 : β₀ = 0
  · refine ⟨1, one_ne_zero, fun σ _ => ?_⟩
    have hα0 : α₀ = 0 := by
      have h1 : ((D_s : ℤ) : K') * α₀ = 0 := by rw [← hβ₀_eq, h0]; rfl
      exact (mul_eq_zero.mp h1).resolve_left hDs_K'
    exact aut_eq_one_of_fix_primitive α₀ hα₀ σ (by rw [hα0, map_zero])
  · refine ⟨β₀, h0, fun σ hσ => ?_⟩
    have hσα : σ α₀ = α₀ := by
      rw [hβ₀_eq, map_mul, map_intCast] at hσ
      exact mul_left_cancel₀ hDs_K' hσ
    exact aut_eq_one_of_fix_primitive α₀ hα₀ σ hσα

/-- For any nonzero `β ∈ 𝓞 K'`, the polynomial `∏_{σ ∈ Gal(K'/ℚ)} (X - σ β)` descends to `ℤ[X]`
with positive degree and nonzero constant term. -/
private lemma exists_char_poly_int (K' : Type*) [Field K'] [NumberField K'] [IsGalois ℚ K']
    (β : 𝓞 K') (hβ_ne : β ≠ 0) :
    ∃ g : ℤ[X], 1 ≤ g.natDegree ∧ g.coeff 0 ≠ 0 ∧
      g.map (algebraMap ℤ (𝓞 K')) = ∏ σ : K' ≃ₐ[ℚ] K', (X - C (autToRingOfIntegers σ β)) := by
  classical
  let gO : (𝓞 K')[X] := ∏ σ : K' ≃ₐ[ℚ] K', (X - C (autToRingOfIntegers σ β))
  have hgO_coeff_int : ∀ k : ℕ, ∃ n : ℤ, gO.coeff k = (n : 𝓞 K') := by
    intro k
    have hfix : ∀ τ : K' ≃ₐ[ℚ] K', τ ((gO.coeff k : 𝓞 K') : K') = ((gO.coeff k : 𝓞 K') : K') := by
      intro τ
      have hmap : gO.map (algebraMap (𝓞 K') K') = ∏ σ : K' ≃ₐ[ℚ] K', (X - C (σ (β : K'))) := by
        dsimp [gO]
        rw [Polynomial.map_prod]
        refine Finset.prod_congr rfl fun σ _ => ?_
        simp [autToRingOfIntegers_coe]
      have hτmap : (gO.map (algebraMap (𝓞 K') K')).map (τ : K' →+* K') =
          gO.map (algebraMap (𝓞 K') K') := by
        rw [hmap, Polynomial.map_prod]
        have h1 : ∀ σ : K' ≃ₐ[ℚ] K',
            (X - C (σ (β : K'))).map (τ : K' →+* K') = X - C ((τ * σ) (β : K')) := by
          intro σ
          simp [AlgEquiv.mul_apply]
        simp_rw [h1]
        exact Fintype.prod_equiv (Equiv.mulLeft τ) _ _ (fun _ => rfl)
      have hcoeff := congrArg (fun P => P.coeff k) hτmap
      simpa [Polynomial.coeff_map] using hcoeff
    have hbot : ((gO.coeff k : 𝓞 K') : K') ∈ (⊥ : IntermediateField ℚ K') :=
      (IsGalois.mem_bot_iff_fixed _).mpr hfix
    obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp hbot
    exact int_of_rat_ringOfIntegers (gO.coeff k) r hr.symm
  choose gcoeff hgcoeff using hgO_coeff_int
  let g : ℤ[X] := ∑ k ∈ Finset.range (gO.natDegree + 1), C (gcoeff k) * X ^ k
  have hg_map : g.map (algebraMap ℤ (𝓞 K')) = gO := by
    ext k
    rw [Polynomial.coeff_map]
    dsimp [g]
    rw [finsetSum_coeff]
    simp_rw [coeff_C_mul, coeff_X_pow]
    by_cases hk : k < gO.natDegree + 1
    · rw [Finset.sum_eq_single k]
      · simp [hgcoeff k]
      · intro b _ hbk; simp [hbk.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
    · rw [Finset.sum_eq_zero]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := gO) (by omega)]; simp
      · intro b hb
        have hbk : b ≠ k := by have := Finset.mem_range.mp hb; omega
        simp [hbk.symm]
  have hg_deg : 1 ≤ g.natDegree := by
    have hdeg_eq : g.natDegree = gO.natDegree := by
      rw [← hg_map, Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
    have hgO_deg : gO.natDegree = Fintype.card (K' ≃ₐ[ℚ] K') := by
      dsimp [gO]
      rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
      simp
    rw [hdeg_eq, hgO_deg]
    exact Fintype.card_pos
  have hg0 : g.coeff 0 ≠ 0 := by
    intro h0
    have hmap0 : gO.coeff 0 = 0 := by
      rw [← hg_map, Polynomial.coeff_map, h0, map_zero]
    have hev0 : gO.eval 0 = 0 := by rw [← Polynomial.coeff_zero_eq_eval_zero, hmap0]
    dsimp [gO] at hev0
    rw [eval_prod] at hev0
    obtain ⟨σ, _, hσ0⟩ := Finset.prod_eq_zero_iff.mp hev0
    rw [eval_sub, eval_X, eval_C, zero_sub, neg_eq_zero] at hσ0
    exact hβ_ne ((autToRingOfIntegers σ).injective (hσ0.trans (map_zero _).symm))
  exact ⟨g, hg_deg, hg0, hg_map⟩

/-- Every finite Galois number field `K' / ℚ` admits a height-one prime ideal `v₀` of `𝓞 K'`
whose `Gal(K'/ℚ)`-stabilizer is trivial. -/
private lemma exists_trivial_stabilizer_prime (K' : Type*) [Field K'] [NumberField K']
    [IsGalois ℚ K'] :
    ∃ v₀ : IsDedekindDomain.HeightOneSpectrum (𝓞 K'),
      ∀ σ : K' ≃ₐ[ℚ] K', actSpectrum σ v₀ = v₀ → σ = 1 := by
  classical
  obtain ⟨β, hβ_ne, hβ_prim⟩ := exists_integral_primitive K'
  obtain ⟨g, hg_deg, hg0, hg_map⟩ := exists_char_poly_int K' β hβ_ne
  let Δ : 𝓞 K' := ∏ σ ∈ Finset.univ.filter (fun σ : K' ≃ₐ[ℚ] K' => σ ≠ 1),
    (β - autToRingOfIntegers σ β)
  have hΔ_ne : Δ ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro σ hσ hzero
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    have heq : β = autToRingOfIntegers σ β := sub_eq_zero.mp hzero
    exact hσ (hβ_prim σ (congrArg (algebraMap (𝓞 K') K') heq.symm))
  obtain ⟨D₀, hD₀_ne, hΔ_dvd⟩ := exists_nonzero_int_multiple Δ hΔ_ne
  obtain ⟨a, q, hq_prime, hq_dvd_ga, hq_ndvd_D₀⟩ :=
    schur_prime_divisor g hg_deg hg0 D₀ hD₀_ne
  have hq_not_unit : ¬ IsUnit (q : 𝓞 K') := by
    rintro ⟨u, hu⟩
    have hinv : (((u⁻¹ : (𝓞 K')ˣ) : 𝓞 K') : K') = algebraMap ℚ K' ((q : ℚ)⁻¹) := by
      have h1 : ((q : 𝓞 K') : K') * (((u⁻¹ : (𝓞 K')ˣ) : 𝓞 K') : K') = 1 := by
        have hmul : (q : 𝓞 K') * ((u⁻¹ : (𝓞 K')ˣ) : 𝓞 K') = 1 := by
          rw [← hu]
          exact Units.mul_inv u
        have := congrArg (algebraMap (𝓞 K') K') hmul
        simpa using this
      have hqcast : ((q : 𝓞 K') : K') = ((q : ℕ) : K') := by simp
      rw [hqcast] at h1
      rw [eq_inv_of_mul_eq_one_right h1, map_inv₀, map_natCast]
    obtain ⟨n, hn⟩ := int_of_rat_ringOfIntegers ((u⁻¹ : (𝓞 K')ˣ) : 𝓞 K') ((q : ℚ)⁻¹) hinv
    have hqn : (q : ℤ) * n = 1 := by
      have h1 : (q : 𝓞 K') * (n : 𝓞 K') = 1 := by rw [← hn, ← hu, Units.mul_inv]
      have h2 : (((q : ℤ) * n : ℤ) : 𝓞 K') = ((1 : ℤ) : 𝓞 K') := by push_cast; exact h1
      exact Int.cast_injective h2
    exact hq_prime.ne_one (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp ⟨n, hqn.symm⟩))
  have hspan_ne_top : Ideal.span {(q : 𝓞 K')} ≠ ⊤ := by
    rw [Ideal.ne_top_iff_one, Ideal.mem_span_singleton]
    exact fun h => hq_not_unit (isUnit_of_dvd_one h)
  obtain ⟨𝔮, h𝔮_max, hq_le_𝔮⟩ := Ideal.exists_le_maximal _ hspan_ne_top
  have hq_mem_𝔮 : (q : 𝓞 K') ∈ 𝔮 := hq_le_𝔮 (Ideal.subset_span (Set.mem_singleton _))
  have h𝔮_ne_bot : 𝔮 ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.mem_bot] at hq_mem_𝔮
    exact hq_prime.ne_zero (Nat.cast_eq_zero.mp hq_mem_𝔮)
  have hga_mem : ((g.eval a : ℤ) : 𝓞 K') ∈ 𝔮 := by
    obtain ⟨k, hk⟩ := hq_dvd_ga
    have : ((g.eval a : ℤ) : 𝓞 K') = (q : 𝓞 K') * (k : 𝓞 K') := by
      have := congrArg (algebraMap ℤ (𝓞 K')) hk
      simpa using this
    rw [this]
    exact 𝔮.mul_mem_right _ hq_mem_𝔮
  have hgO_eval : (∏ σ : K' ≃ₐ[ℚ] K', (X - C (autToRingOfIntegers σ β))).eval (a : 𝓞 K') =
      ((g.eval a : ℤ) : 𝓞 K') := by
    rw [← hg_map]
    change (g.map (algebraMap ℤ (𝓞 K'))).eval (algebraMap ℤ (𝓞 K') a) =
      algebraMap ℤ (𝓞 K') (g.eval a)
    rw [Polynomial.eval_map]
    exact (Polynomial.hom_eval₂ g (RingHom.id ℤ) (algebraMap ℤ (𝓞 K')) a).symm
  rw [← hgO_eval, eval_prod] at hga_mem
  have h𝔮_prime : 𝔮.IsPrime := h𝔮_max.isPrime
  obtain ⟨σ₀, _, hσ₀_mem⟩ := (h𝔮_prime.prod_mem_iff).mp hga_mem
  rw [eval_sub, eval_X, eval_C] at hσ₀_mem
  let v : IsDedekindDomain.HeightOneSpectrum (𝓞 K') := ⟨𝔮, h𝔮_prime, h𝔮_ne_bot⟩
  let v₀ : IsDedekindDomain.HeightOneSpectrum (𝓞 K') := actSpectrum σ₀⁻¹ v
  have haβ_mem : (a : 𝓞 K') - β ∈ v₀.asIdeal := by
    have h1 : autToRingOfIntegers σ₀⁻¹ ((a : 𝓞 K') - autToRingOfIntegers σ₀ β) ∈ v₀.asIdeal :=
      Ideal.mem_map_of_mem _ hσ₀_mem
    have h2 : autToRingOfIntegers σ₀⁻¹ ((a : 𝓞 K') - autToRingOfIntegers σ₀ β) =
        (a : 𝓞 K') - β := by
      rw [map_sub, map_intCast, ← autToRingOfIntegers_mul, inv_mul_cancel, autToRingOfIntegers_one]
    rwa [h2] at h1
  have hq_mem_v₀ : (q : 𝓞 K') ∈ v₀.asIdeal := by
    have h1 : autToRingOfIntegers σ₀⁻¹ (q : 𝓞 K') ∈ v₀.asIdeal :=
      Ideal.mem_map_of_mem _ hq_mem_𝔮
    rwa [map_natCast] at h1
  refine ⟨v₀, fun τ hτ => ?_⟩
  by_contra hτ_ne
  have hτaβ : (a : 𝓞 K') - autToRingOfIntegers τ β ∈ v₀.asIdeal := by
    have h1 : autToRingOfIntegers τ ((a : 𝓞 K') - β) ∈ (actSpectrum τ v₀).asIdeal :=
      Ideal.mem_map_of_mem _ haβ_mem
    rw [hτ, map_sub, map_intCast] at h1
    exact h1
  have hβ_sub : β - autToRingOfIntegers τ β ∈ v₀.asIdeal := by
    have h1 := v₀.asIdeal.sub_mem hτaβ haβ_mem
    have h2 : ((a : 𝓞 K') - autToRingOfIntegers τ β) - ((a : 𝓞 K') - β) =
        β - autToRingOfIntegers τ β := by ring
    rwa [h2] at h1
  have hΔ_mem : Δ ∈ v₀.asIdeal := by
    have hτ_in : τ ∈ Finset.univ.filter (fun σ : K' ≃ₐ[ℚ] K' => σ ≠ 1) := by simp [hτ_ne]
    dsimp [Δ]
    rw [← Finset.mul_prod_erase _ _ hτ_in]
    exact v₀.asIdeal.mul_mem_right _ hβ_sub
  have hD₀_mem : (D₀ : 𝓞 K') ∈ v₀.asIdeal := by
    obtain ⟨c, hc⟩ := hΔ_dvd
    rw [hc]
    exact v₀.asIdeal.mul_mem_right _ hΔ_mem
  have hcop : IsCoprime (q : ℤ) D₀ := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    rcases (Nat.dvd_prime hq_prime).mp (Nat.gcd_dvd_left q D₀.natAbs) with h1 | hqeq
    · exact h1
    · exfalso
      exact hq_ndvd_D₀ (Int.natCast_dvd.mpr (hqeq ▸ Nat.gcd_dvd_right q D₀.natAbs))
  obtain ⟨u, w, huw⟩ := hcop
  have hone_mem : (1 : 𝓞 K') ∈ v₀.asIdeal := by
    have h1 : (u : 𝓞 K') * (q : 𝓞 K') + (w : 𝓞 K') * (D₀ : 𝓞 K') = 1 := by
      have := congrArg (algebraMap ℤ (𝓞 K')) huw
      simpa using this
    rw [← h1]
    exact v₀.asIdeal.add_mem (v₀.asIdeal.mul_mem_left _ hq_mem_v₀)
      (v₀.asIdeal.mul_mem_left _ hD₀_mem)
  exact v₀.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hone_mem isUnit_one)

/-- Using CRT in `𝓞 K'`, construct a uniformizer `π ∈ 𝓞 K'` at `v₀` which is a unit at all
other conjugates `actSpectrum τ v₀` (`τ ≠ 1`). -/
private lemma exists_crt_uniformizer (K' : Type*) [Field K'] [NumberField K'] [IsGalois ℚ K']
    (v₀ : IsDedekindDomain.HeightOneSpectrum (𝓞 K'))
    (hstab : ∀ σ : K' ≃ₐ[ℚ] K', actSpectrum σ v₀ = v₀ → σ = 1) :
    ∃ π : 𝓞 K', v₀.intValuation π = WithZero.exp (-1 : ℤ) ∧
      ∀ τ : K' ≃ₐ[ℚ] K', τ ≠ 1 → (actSpectrum τ v₀).intValuation π = 1 := by
  classical
  obtain ⟨π₀, hπ₀⟩ := v₀.intValuation_exists_uniformizer
  let I : (K' ≃ₐ[ℚ] K') → Ideal (𝓞 K') :=
    fun τ => if τ = 1 then v₀.asIdeal ^ 2 else (actSpectrum τ v₀).asIdeal
  have hmax_act : ∀ τ : K' ≃ₐ[ℚ] K', (actSpectrum τ v₀).asIdeal.IsMaximal := fun τ =>
    (actSpectrum τ v₀).isMaximal
  have hpair : Pairwise (fun σ τ : K' ≃ₐ[ℚ] K' => IsCoprime (I σ) (I τ)) := by
    intro σ τ hne
    have hdistinct : (actSpectrum σ v₀).asIdeal ≠ (actSpectrum τ v₀).asIdeal := by
      intro heq
      have hspec : actSpectrum (τ⁻¹ * σ) v₀ = v₀ := by
        rw [actSpectrum_mul]
        have h1 : actSpectrum σ v₀ = actSpectrum τ v₀ :=
          IsDedekindDomain.HeightOneSpectrum.ext heq
        rw [h1, ← actSpectrum_mul, inv_mul_cancel, actSpectrum_one]
      have h1 := hstab (τ⁻¹ * σ) hspec
      exact hne (inv_mul_eq_one.mp h1).symm
    have hcop_base : IsCoprime (actSpectrum σ v₀).asIdeal (actSpectrum τ v₀).asIdeal :=
      Ideal.isCoprime_iff_sup_eq.mpr
        (Ideal.IsMaximal.coprime_of_ne (hmax_act σ) (hmax_act τ) hdistinct)
    dsimp [I]
    by_cases hσ : σ = 1
    · by_cases hτ : τ = 1
      · exact absurd (hσ.trans hτ.symm) hne
      · simp only [hσ, hτ, ↓reduceIte]
        rw [hσ, actSpectrum_one] at hcop_base
        exact hcop_base.pow_left
    · by_cases hτ : τ = 1
      · simp only [hσ, hτ, ↓reduceIte]
        rw [hτ, actSpectrum_one] at hcop_base
        exact hcop_base.pow_right
      · simp only [hσ, hτ, ↓reduceIte]
        exact hcop_base
  let target : ∀ τ : K' ≃ₐ[ℚ] K', 𝓞 K' ⧸ I τ :=
    fun τ => if τ = 1 then Ideal.Quotient.mk (I τ) π₀ else Ideal.Quotient.mk (I τ) 1
  obtain ⟨qπ, hqπ⟩ := Ideal.quotientInfToPiQuotient_surj hpair target
  obtain ⟨π, rfl⟩ := Ideal.Quotient.mk_surjective qπ
  have hmod : ∀ τ : K' ≃ₐ[ℚ] K', Ideal.Quotient.mk (I τ) π = target τ := by
    intro τ
    have := congrFun hqπ τ
    simpa [Ideal.quotientInfToPiQuotient_mk'] using this
  refine ⟨π, ?_, ?_⟩
  · have hsub0 : π - π₀ ∈ I 1 := by
      have h1 := hmod 1
      dsimp only [target] at h1
      rw [if_pos rfl] at h1
      exact Ideal.Quotient.eq.mp h1
    have hsub : π - π₀ ∈ v₀.asIdeal ^ 2 := by
      simpa only [I, ↓reduceIte] using hsub0
    have hπ₀_mem : π₀ ∈ v₀.asIdeal := by
      rw [← IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem, hπ₀]
      exact WithZero.exp_lt_exp.mpr (by omega)
    have hπ₀_not_sq : π₀ ∉ v₀.asIdeal ^ 2 := by
      rw [← IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_mem, hπ₀]
      intro hle
      have hlt : (-1 : ℤ) ≤ -2 := WithZero.exp_le_exp.mp hle
      omega
    have hπ_mem : π ∈ v₀.asIdeal := by
      have hsq : v₀.asIdeal ^ 2 ≤ v₀.asIdeal := Ideal.pow_le_self (by omega)
      have := v₀.asIdeal.add_mem (hsq hsub) hπ₀_mem
      rwa [sub_add_cancel] at this
    have hπ_not_sq : π ∉ v₀.asIdeal ^ 2 := by
      intro hmem
      apply hπ₀_not_sq
      have := (v₀.asIdeal ^ 2).sub_mem hmem hsub
      rwa [sub_sub_cancel] at this
    have hπ_ne : π ≠ 0 := fun h0 => hπ_not_sq (by rw [h0]; exact (v₀.asIdeal ^ 2).zero_mem)
    obtain ⟨a, ha⟩ := WithZero.ne_zero_iff_exists.mp (v₀.intValuation_ne_zero π hπ_ne)
    have hlt1 : (a : WithZero (Multiplicative ℤ)) < WithZero.exp (0 : ℤ) := by
      rw [ha]
      exact (v₀.intValuation_lt_one_iff_mem π).mpr hπ_mem
    have hnot2 : ¬ ((a : WithZero (Multiplicative ℤ)) ≤ WithZero.exp (-(2 : ℕ) : ℤ)) := by
      rw [ha, IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_mem]
      exact hπ_not_sq
    have ha_int : Multiplicative.toAdd a = -1 := by
      have h1 : Multiplicative.toAdd a < 0 :=
        Multiplicative.toAdd_lt.mpr (WithZero.coe_lt_coe.mp hlt1)
      have h2 : ¬ (Multiplicative.toAdd a ≤ -2) := fun hle =>
        hnot2 (WithZero.coe_le_coe.mpr (Multiplicative.toAdd_le.mp hle))
      omega
    rw [← ha]
    change (a : WithZero (Multiplicative ℤ)) = WithZero.exp (-1 : ℤ)
    rw [← ha_int]
    rfl
  · intro τ hτ
    have hsub0 : π - 1 ∈ I τ := by
      have h1 := hmod τ
      dsimp only [target] at h1
      rw [if_neg hτ] at h1
      exact Ideal.Quotient.eq.mp h1
    have hsub : π - 1 ∈ (actSpectrum τ v₀).asIdeal := by
      simpa only [I, hτ, ↓reduceIte] using hsub0
    have hnot : π ∉ (actSpectrum τ v₀).asIdeal := by
      intro hmem
      have hone : (1 : 𝓞 K') ∈ (actSpectrum τ v₀).asIdeal := by
        have := (actSpectrum τ v₀).asIdeal.sub_mem hmem hsub
        rwa [sub_sub_cancel] at this
      exact (actSpectrum τ v₀).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hone isUnit_one)
    exact IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff.mpr hnot

/-- Given `H ≤ Gal(K'/ℚ)` and a character `ω : Gal(K'/ℚ) →* (ZMod p)ˣ`, build an `H`-equivariant
Kummer element `α ∈ 𝓞 K'` with controlled valuations at all conjugates of `v₀`. -/
private lemma exists_kummer_element (K' : Type*) [Field K'] [NumberField K'] [IsGalois ℚ K']
    (p : ℕ) [Fact p.Prime]
    (H : Subgroup (K' ≃ₐ[ℚ] K')) (ω : (K' ≃ₐ[ℚ] K') →* (ZMod p)ˣ) :
    ∃ (v₀ : IsDedekindDomain.HeightOneSpectrum (𝓞 K')) (α : 𝓞 K'),
      α ≠ 0 ∧
      (∀ γ : H, ∃ β : 𝓞 K', β ≠ 0 ∧
        α ^ ((ω γ.1 : ZMod p).val) = autToRingOfIntegers γ.1 α * β ^ p) ∧
      (∀ σ : K' ≃ₐ[ℚ] K',
        (actSpectrum σ v₀).valuation K' (σ (α : K')) = WithZero.exp (-1 : ℤ)) ∧
      (∀ σ τ : K' ≃ₐ[ℚ] K', σ⁻¹ * τ ∉ H →
        (actSpectrum τ v₀).valuation K' (σ (α : K')) = 1) := by
  classical
  obtain ⟨v₀, hstab⟩ := exists_trivial_stabilizer_prime K'
  obtain ⟨π, hπ_one, hπ_other⟩ := exists_crt_uniformizer K' v₀ hstab
  have hπ_ne : π ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hπ_one
    exact WithZero.zero_ne_coe hπ_one
  let _ : Fintype H := Fintype.ofFinite H
  let α : 𝓞 K' := ∏ δ : H, (autToRingOfIntegers δ.1 π) ^ ((ω δ.1)⁻¹ : ZMod p).val
  have hα_ne : α ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro δ _
    apply pow_ne_zero
    intro h0
    exact hπ_ne ((autToRingOfIntegers δ.1).injective (h0.trans (map_zero _).symm))
  have hequiv : ∀ γ : H, ∃ β : 𝓞 K', β ≠ 0 ∧
      α ^ ((ω γ.1 : ZMod p).val) = autToRingOfIntegers γ.1 α * β ^ p := by
    intro γ
    let qexp : H → ℕ := fun δ =>
      (((ω δ.1)⁻¹ : ZMod p).val * ((ω γ.1 : ZMod p).val)) / p
    let β : 𝓞 K' := ∏ δ : H, (autToRingOfIntegers δ.1 π) ^ qexp δ
    have hβ_ne : β ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro δ _
      apply pow_ne_zero
      intro h0
      exact hπ_ne ((autToRingOfIntegers δ.1).injective (h0.trans (map_zero _).symm))
    refine ⟨β, hβ_ne, ?_⟩
    have hγα : autToRingOfIntegers γ.1 α =
        ∏ δ : H, (autToRingOfIntegers δ.1 π) ^ (((ω (γ.1⁻¹ * δ.1))⁻¹ : ZMod p).val) := by
      dsimp [α]
      rw [map_prod]
      have h1 : ∀ δ : H, autToRingOfIntegers γ.1
          ((autToRingOfIntegers δ.1 π) ^ ((ω δ.1)⁻¹ : ZMod p).val) =
          (autToRingOfIntegers (γ.1 * δ.1) π) ^ ((ω δ.1)⁻¹ : ZMod p).val := by
        intro δ
        rw [map_pow, ← autToRingOfIntegers_mul]
      simp_rw [h1]
      refine Fintype.prod_equiv (Equiv.mulLeft γ) _ _ fun δ => ?_
      change (autToRingOfIntegers (γ.1 * δ.1) π) ^ ((ω δ.1)⁻¹ : ZMod p).val =
        (autToRingOfIntegers (γ.1 * δ.1) π) ^ ((ω (γ.1⁻¹ * (γ.1 * δ.1)))⁻¹ : ZMod p).val
      rw [inv_mul_cancel_left]
    rw [hγα]
    dsimp [α, β]
    rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun δ _ => ?_
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    have hmod_eq : ((ω (γ.1⁻¹ * δ.1))⁻¹ : ZMod p).val =
        (((ω δ.1)⁻¹ : ZMod p).val * ((ω γ.1 : ZMod p).val)) % p := by
      have hunit : ((ω (γ.1⁻¹ * δ.1) : (ZMod p)ˣ) : ZMod p)⁻¹ =
          ((ω δ.1 : (ZMod p)ˣ) : ZMod p)⁻¹ * ((ω γ.1 : (ZMod p)ˣ) : ZMod p) := by
        rw [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val, mul_inv, inv_inv, mul_comm]
      rw [hunit, ZMod.val_mul]
    rw [hmod_eq, mul_comm (qexp δ) p]
    exact (Nat.mod_add_div _ p).symm
  have hval_gen : ∀ ρ : K' ≃ₐ[ℚ] K',
      (actSpectrum ρ v₀).intValuation α =
        if ρ ∈ H then WithZero.exp (-(((ω ρ)⁻¹ : ZMod p).val : ℤ)) else 1 := by
    intro ρ
    dsimp [α]
    rw [map_prod]
    have hfactor : ∀ δ : H,
        (actSpectrum ρ v₀).intValuation
          ((autToRingOfIntegers δ.1 π) ^ ((ω δ.1)⁻¹ : ZMod p).val) =
        ((actSpectrum (δ.1⁻¹ * ρ) v₀).intValuation π) ^ ((ω δ.1)⁻¹ : ZMod p).val := by
      intro δ
      rw [map_pow]
      congr 1
      have hspec : actSpectrum ρ v₀ = actSpectrum δ.1 (actSpectrum (δ.1⁻¹ * ρ) v₀) := by
        rw [← actSpectrum_mul, mul_inv_cancel_left]
      rw [hspec, actSpectrum_intValuation]
    simp_rw [hfactor]
    split_ifs with hρ
    · let δ₀ : H := ⟨ρ, hρ⟩
      rw [Finset.prod_eq_single δ₀]
      · simp only [δ₀, inv_mul_cancel, actSpectrum_one, hπ_one]
        rw [← WithZero.exp_nsmul, smul_neg, nsmul_eq_mul, mul_one, ← WithZero.exp_neg]
      · intro δ _ hne
        have hne1 : δ.1⁻¹ * ρ ≠ 1 := fun h1 => hne (Subtype.ext (inv_mul_eq_one.mp h1))
        rw [hπ_other _ hne1, one_pow]
      · intro hnot; exact absurd (Finset.mem_univ δ₀) hnot
    · apply Finset.prod_eq_one
      intro δ _
      have hne1 : δ.1⁻¹ * ρ ≠ 1 := by
        intro h1
        have hEq : ρ = δ.1 := (inv_mul_eq_one.mp h1).symm
        exact hρ (hEq ▸ δ.2)
      rw [hπ_other _ hne1, one_pow]
  refine ⟨v₀, α, hα_ne, hequiv, ?_, ?_⟩
  · intro σ
    rw [actSpectrum_valuation, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
    have h1 := hval_gen 1
    simp only [actSpectrum_one, H.one_mem, ↓reduceIte, map_one, inv_one, Units.val_one,
      ZMod.val_one, Nat.cast_one] at h1
    exact h1
  · intro σ τ hnot
    have hspec : actSpectrum τ v₀ = actSpectrum σ (actSpectrum (σ⁻¹ * τ) v₀) := by
      rw [← actSpectrum_mul, mul_inv_cancel_left]
    rw [hspec, actSpectrum_valuation, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
      hval_gen (σ⁻¹ * τ), if_neg hnot]

end TrivialStabilizerAndKummerElement

section CapelliAndKummerTower

/-- Any monic divisor of a product of linear factors `∏ i ∈ s, (X - C (r i))` over a field `L`
is itself a product over a subset `t ⊆ s`. -/
private lemma monic_dvd_prod_X_sub_C {L ι : Type*} [Field L] [DecidableEq ι]
    (r : ι → L) : ∀ (s : Finset ι) (h : L[X]), h.Monic →
    h ∣ ∏ i ∈ s, (X - C (r i)) →
    ∃ t ⊆ s, h = ∏ i ∈ t, (X - C (r i)) := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro h hh hdvd
    rw [Finset.prod_empty] at hdvd
    refine ⟨∅, Finset.Subset.refl _, ?_⟩
    rw [Finset.prod_empty]
    exact Polynomial.eq_one_of_monic_natDegree_zero hh (Polynomial.natDegree_eq_zero_of_isUnit
      (isUnit_of_dvd_one hdvd))
  | @insert a s ha ih =>
    intro h hh hdvd
    rw [Finset.prod_insert ha] at hdvd
    have hprime : Prime (X - C (r a) : L[X]) := Polynomial.prime_X_sub_C (r a)
    by_cases hdiv : (X - C (r a) : L[X]) ∣ h
    · obtain ⟨h', hh'⟩ := hdiv
      have hh'_monic : h'.Monic := by
        have h1 : (X - C (r a) : L[X]).Monic := monic_X_sub_C (r a)
        have hlc : h.leadingCoeff = (X - C (r a) : L[X]).leadingCoeff * h'.leadingCoeff := by
          rw [hh', leadingCoeff_mul]
        rw [hh.leadingCoeff, h1.leadingCoeff, one_mul] at hlc
        exact hlc.symm
      have hdvd' : h' ∣ ∏ i ∈ s, (X - C (r i)) := by
        obtain ⟨q, hq⟩ := hdvd
        refine ⟨q, ?_⟩
        have hne : (X - C (r a) : L[X]) ≠ 0 := (monic_X_sub_C (r a)).ne_zero
        apply mul_left_cancel₀ hne
        calc (X - C (r a)) * ∏ i ∈ s, (X - C (r i)) = h * q := hq
          _ = (X - C (r a)) * (h' * q) := by rw [hh', mul_assoc]
      obtain ⟨t, hts, ht⟩ := ih h' hh'_monic hdvd'
      have hat : a ∉ t := fun hmem => ha (hts hmem)
      refine ⟨insert a t, Finset.insert_subset_insert a hts, ?_⟩
      rw [Finset.prod_insert hat, hh', ht]
    · have hcop : IsCoprime (X - C (r a) : L[X]) h :=
        (hprime.irreducible.coprime_iff_not_dvd).mpr hdiv
      have hdvd' : h ∣ ∏ i ∈ s, (X - C (r i)) := hcop.symm.dvd_of_dvd_mul_left hdvd
      obtain ⟨t, hts, ht⟩ := ih h hh hdvd'
      exact ⟨t, hts.trans (Finset.subset_insert a s), ht⟩

/-- Prime Capelli irreducibility: if `E` contains a primitive `p`-th root of unity (`p` prime)
and `a ∈ E` is not a `p`-th power in `E` (while `x ∈ L` satisfies `x ^ p = a`), then
`X ^ p - C a` is irreducible over `E`. -/
private lemma capelli_prime {E L : Type*} [Field E] [Field L] [Algebra E L]
    (p : ℕ) (hp : p.Prime) (ζ : E) (hζ : IsPrimitiveRoot ζ p)
    (a : E) (ha : ∀ y : E, y ^ p ≠ a)
    (x : L) (hx : x ^ p = algebraMap E L a) :
    Irreducible (X ^ p - C a : E[X]) := by
  classical
  have ha_ne : a ≠ 0 := fun h0 => ha 0 (by rw [zero_pow hp.ne_zero, h0])
  have hx_ne : x ≠ 0 := by
    intro h0
    have h1 : algebraMap E L a = 0 := by rw [← hx, h0, zero_pow hp.ne_zero]
    exact ha_ne ((algebraMap E L).injective (h1.trans (map_zero _).symm))
  have hζL : IsPrimitiveRoot (algebraMap E L ζ) p := hζ.map_of_injective (algebraMap E L).injective
  have hmonic : (X ^ p - C a : E[X]).Monic := monic_X_pow_sub_C a hp.ne_zero
  have hdeg : (X ^ p - C a : E[X]).natDegree = p := natDegree_X_pow_sub_C
  -- Factor X^p - a in L[X] as ∏_{k : Fin p} (X - ζ^k x).
  let r : Fin p → L := fun k => algebraMap E L ζ ^ k.val * x
  have hr_inj : Function.Injective r := by
    intro i j hij
    have hpow : algebraMap E L ζ ^ i.val = algebraMap E L ζ ^ j.val :=
      mul_right_cancel₀ hx_ne hij
    exact Fin.ext (hζL.pow_inj i.isLt j.isLt hpow)
  have hfactor : (X ^ p - C a : E[X]).map (algebraMap E L) = ∏ k : Fin p, (X - C (r k)) := by
    have hmap : (X ^ p - C a : E[X]).map (algebraMap E L) = X ^ p - C (algebraMap E L a) := by
      simp
    rw [hmap]
    have hprod_monic : (∏ k : Fin p, (X - C (r k))).Monic :=
      monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
    have hprod_deg : (∏ k : Fin p, (X - C (r k))).natDegree = p := by
      rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
      simp
    have hprod_dvd : (∏ k : Fin p, (X - C (r k))) ∣ (X ^ p - C (algebraMap E L a)) := by
      refine Finset.prod_dvd_of_coprime ?_ ?_
      · intro i _ j _ hij
        refine Polynomial.isCoprime_X_sub_C_of_isUnit_sub ?_
        exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (fun h => hij (hr_inj h)))
      · intro k _
        rw [Polynomial.dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, eval_X, eval_C]
        dsimp [r]
        rw [mul_pow, ← pow_mul, mul_comm k.val p, pow_mul, hζL.pow_eq_one, one_pow, one_mul, hx,
          sub_self]
    have hL_monic : (X ^ p - C (algebraMap E L a) : L[X]).Monic :=
      monic_X_pow_sub_C (algebraMap E L a) hp.ne_zero
    have hL_deg : (X ^ p - C (algebraMap E L a) : L[X]).natDegree = p := natDegree_X_pow_sub_C
    exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le hprod_monic hL_monic hprod_dvd (by omega)
  -- Assume a nontrivial factorization f * g = X^p - C a in E[X] and derive a p-th root in E.
  rw [irreducible_iff]
  refine ⟨fun hu => by
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [hdeg] at h0
    exact hp.ne_zero h0, ?_⟩
  intro f g hfg
  by_contra hnot
  push Not at hnot
  obtain ⟨hf_nu, hg_nu⟩ := hnot
  have hf_ne : f ≠ 0 := fun h0 => hmonic.ne_zero (by rw [hfg, h0, zero_mul])
  have hg_ne : g ≠ 0 := fun h0 => hmonic.ne_zero (by rw [hfg, h0, mul_zero])
  have hf_deg_pos : 1 ≤ f.natDegree := by
    by_contra h0
    have hfd : f.natDegree = 0 := by omega
    exact hf_nu (Polynomial.isUnit_iff_degree_eq_zero.mpr
      (by rw [Polynomial.degree_eq_natDegree hf_ne, hfd]; rfl))
  have hg_deg_pos : 1 ≤ g.natDegree := by
    by_contra h0
    have hgd : g.natDegree = 0 := by omega
    exact hg_nu (Polynomial.isUnit_iff_degree_eq_zero.mpr
      (by rw [Polynomial.degree_eq_natDegree hg_ne, hgd]; rfl))
  have hsum_deg : f.natDegree + g.natDegree = p := by
    rw [← Polynomial.natDegree_mul hf_ne hg_ne, ← hfg, hdeg]
  let d : ℕ := f.natDegree
  have hd_lt : d < p := by omega
  let f₁ : E[X] := C (f.leadingCoeff)⁻¹ * f
  have hf₁_monic : f₁.Monic := by
    rw [Polynomial.Monic, leadingCoeff_mul, leadingCoeff_C,
      inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hf_ne)]
  have hf₁_deg : f₁.natDegree = d := by
    dsimp [f₁, d]
    rw [natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hf_ne))]
  have hf₁_dvd : f₁.map (algebraMap E L) ∣ ∏ k : Fin p, (X - C (r k)) := by
    rw [← hfactor]
    have hdvd_E : f₁ ∣ X ^ p - C a := by
      refine ⟨C f.leadingCoeff * g, ?_⟩
      dsimp [f₁]
      rw [hfg]
      have hlc : C (f.leadingCoeff)⁻¹ * C f.leadingCoeff = (1 : E[X]) := by
        rw [← map_mul, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hf_ne), map_one]
      calc f * g = (C (f.leadingCoeff)⁻¹ * C f.leadingCoeff) * (f * g) := by rw [hlc, one_mul]
        _ = C (f.leadingCoeff)⁻¹ * f * (C f.leadingCoeff * g) := by ring
    exact Polynomial.map_dvd (algebraMap E L) hdvd_E
  obtain ⟨t, _ht_sub, ht_eq⟩ := monic_dvd_prod_X_sub_C r Finset.univ
    (f₁.map (algebraMap E L)) (hf₁_monic.map (algebraMap E L)) hf₁_dvd
  have ht_card : t.card = d := by
    have h1 : (f₁.map (algebraMap E L)).natDegree = d := by
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap E L).injective, hf₁_deg]
    rw [ht_eq, natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)] at h1
    simpa using h1
  have hconst_L : algebraMap E L (f₁.coeff 0) =
      algebraMap E L ((-1 : E) ^ d * ∏ k ∈ t, ζ ^ k.val) * x ^ d := by
    have hev : (f₁.map (algebraMap E L)).eval 0 = algebraMap E L (f₁.coeff 0) := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]
    rw [← hev, ht_eq, eval_prod]
    have h1 : ∀ k ∈ t, (X - C (r k)).eval 0 = (-1 : L) * (algebraMap E L ζ ^ k.val) * x := by
      intro k _
      rw [eval_sub, eval_X, eval_C]
      dsimp [r]
      ring
    rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.prod_const, ht_card, map_mul, map_pow, map_neg, map_one, map_prod]
    congr 1
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [map_pow]
  let c₀ : E := (-1 : E) ^ d * ∏ k ∈ t, ζ ^ k.val
  have hc₀_ne : c₀ ≠ 0 := by
    apply mul_ne_zero (pow_ne_zero d (by norm_num))
    apply Finset.prod_ne_zero_iff.mpr
    intro k _
    exact pow_ne_zero _ (hζ.ne_zero hp.ne_zero)
  let u : E := c₀⁻¹ * f₁.coeff 0
  have hu_eq : algebraMap E L u = x ^ d := by
    dsimp [u]
    rw [map_mul, map_inv₀, hconst_L, ← mul_assoc,
      inv_mul_cancel₀ (map_ne_zero_iff (algebraMap E L) (algebraMap E L).injective |>.mpr hc₀_ne),
      one_mul]
  have hcop : Nat.Coprime d p :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hf_deg_pos hd_lt)).symm
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let m : ℕ := ((ZMod.unitOfCoprime d hcop)⁻¹ : (ZMod p)ˣ).val.val
  have hmod1 : (m * d) % p = 1 := by
    have h1 : ((m * d : ℕ) : ZMod p) = (1 : ZMod p) := by
      rw [Nat.cast_mul]
      have hm : (m : ZMod p) = ((ZMod.unitOfCoprime d hcop)⁻¹ : (ZMod p)ˣ).val :=
        ZMod.natCast_zmod_val _
      have hd' : (d : ZMod p) = (ZMod.unitOfCoprime d hcop : ZMod p) := rfl
      rw [hm, hd']
      exact Units.inv_mul (ZMod.unitOfCoprime d hcop)
    have h2 : (m * d) % p = 1 % p :=
      (ZMod.natCast_eq_natCast_iff' (m * d) 1 p).mp (by simpa using h1)
    rwa [Nat.mod_eq_of_lt hp.one_lt] at h2
  let q : ℕ := (m * d) / p
  have hbez : m * d = 1 + p * q := by
    have h1 := (Nat.mod_add_div (m * d) p).symm
    rwa [hmod1] at h1
  let y : E := u ^ m / a ^ q
  apply ha y
  apply (algebraMap E L).injective
  have hy_L : algebraMap E L y = x := by
    dsimp [y]
    rw [map_div₀, map_pow, map_pow, hu_eq, ← hx, ← pow_mul, ← pow_mul, mul_comm d m, hbez,
      pow_add, pow_one, mul_div_cancel_right₀ _ (pow_ne_zero _ hx_ne)]
  rw [map_pow, hy_L, hx]

/-- Single cyclic Kummer step: adjoining a `p`-th root `x` of a non-`p`-th-power `a ∈ E`
gives a degree-`p` extension `F = E(x)` such that every `b ∈ E \ {0}` becoming a `p`-th power
in `F` has the form `a ^ c * z ^ p` in `E`. -/
private lemma cyclic_kummer_step {E L : Type*} [Field E] [Field L] [Algebra E L]
    (p : ℕ) (hp : p.Prime) (ζ : E) (hζ : IsPrimitiveRoot ζ p)
    (a : E) (ha : ∀ y : E, y ^ p ≠ a)
    (x : L) (hx : x ^ p = algebraMap E L a) :
    Module.finrank E (IntermediateField.adjoin E ({x} : Set L)) = p ∧
    ∀ b : E, b ≠ 0 →
      (∃ y ∈ IntermediateField.adjoin E ({x} : Set L), y ^ p = algebraMap E L b) →
      ∃ (c : ℕ) (z : E), b = a ^ c * z ^ p := by
  have hirr : Irreducible (X ^ p - C a : E[X]) := capelli_prime p hp ζ hζ a ha x hx
  have hmonic : (X ^ p - C a : E[X]).Monic := monic_X_pow_sub_C a hp.ne_zero
  have haeval : aeval x (X ^ p - C a : E[X]) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, hx, sub_self]
  have hx_int : IsIntegral E x := ⟨X ^ p - C a, hmonic, haeval⟩
  have hmin : minpoly E x = X ^ p - C a :=
    (minpoly.eq_of_irreducible_of_monic hirr haeval hmonic).symm
  let pb : PowerBasis E (IntermediateField.adjoin E ({x} : Set L)) :=
    IntermediateField.adjoin.powerBasis hx_int
  have hpb_dim : pb.dim = p := by
    have h1 : pb.dim = (minpoly E x).natDegree := rfl
    rw [h1, hmin, natDegree_X_pow_sub_C]
  have hfinrank : Module.finrank E (IntermediateField.adjoin E ({x} : Set L)) = p := by
    rw [pb.finrank, hpb_dim]
  refine ⟨hfinrank, ?_⟩
  intro b hb_ne ⟨yL, hyL_mem, hyL_pow⟩
  let y : IntermediateField.adjoin E ({x} : Set L) := ⟨yL, hyL_mem⟩
  have hx_mem : x ∈ IntermediateField.adjoin E ({x} : Set L) :=
    IntermediateField.mem_adjoin_simple_self E x
  have hpb_gen_val : (pb.gen : L) = x := rfl
  let x' : IntermediateField.adjoin E ({x} : Set L) :=
    algebraMap E (IntermediateField.adjoin E ({x} : Set L)) ζ * pb.gen
  have hx'_pow : x' ^ p = algebraMap E (IntermediateField.adjoin E ({x} : Set L)) a := by
    apply Subtype.ext
    change (algebraMap E L ζ * x) ^ p = algebraMap E L a
    rw [mul_pow, ← map_pow, hζ.pow_eq_one, map_one, one_mul, hx]
  have hpb_gen_pow : pb.gen ^ p = algebraMap E (IntermediateField.adjoin E ({x} : Set L)) a := by
    apply Subtype.ext
    exact hx
  have hmin_pb : minpoly E pb.gen = X ^ p - C a := by
    have h1 : minpoly E pb.gen = minpoly E x := by
      have hinj : Function.Injective (IntermediateField.adjoin E ({x} : Set L)).val :=
        Subtype.val_injective
      exact (minpoly.algHom_eq (IntermediateField.adjoin E ({x} : Set L)).val hinj pb.gen).symm
    rw [h1, hmin]
  have hx'_eval : aeval x' (minpoly E pb.gen) = 0 := by
    rw [hmin_pb, map_sub, map_pow, aeval_X, aeval_C, hx'_pow, sub_self]
  let σ : IntermediateField.adjoin E ({x} : Set L) →ₐ[E]
      IntermediateField.adjoin E ({x} : Set L) := pb.lift x' hx'_eval
  have hσ_gen : σ pb.gen = x' := pb.lift_gen x' hx'_eval
  have hy_pow : y ^ p = algebraMap E (IntermediateField.adjoin E ({x} : Set L)) b := by
    apply Subtype.ext
    exact hyL_pow
  have hy_ne : y ≠ 0 := by
    intro h0
    have h1 : algebraMap E (IntermediateField.adjoin E ({x} : Set L)) b = 0 := by
      rw [← hy_pow, h0, zero_pow hp.ne_zero]
    exact hb_ne ((algebraMap E _).injective (h1.trans (map_zero _).symm))
  have hσy_pow : (σ y / y) ^ p = 1 := by
    rw [div_pow, ← map_pow, hy_pow, σ.commutes, div_self]
    exact (map_ne_zero_iff (algebraMap E _) (algebraMap E _).injective).mpr hb_ne
  have hζF : IsPrimitiveRoot (algebraMap E (IntermediateField.adjoin E ({x} : Set L)) ζ) p :=
    hζ.map_of_injective (algebraMap E _).injective
  let _ : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨c, _hc_lt, hc_eq⟩ := hζF.eq_pow_of_pow_eq_one hσy_pow
  have hσy : σ y = algebraMap E (IntermediateField.adjoin E ({x} : Set L)) ζ ^ c * y := by
    rw [hc_eq, div_mul_cancel₀ _ hy_ne]
  have hgen_ne : pb.gen ≠ 0 := by
    intro h0
    have ha0 : a = 0 := by
      have h1 : algebraMap E (IntermediateField.adjoin E ({x} : Set L)) a = 0 := by
        rw [← hpb_gen_pow, h0, zero_pow hp.ne_zero]
      exact (algebraMap E _).injective (h1.trans (map_zero _).symm)
    exact ha 0 (by rw [zero_pow hp.ne_zero, ha0])
  let z : IntermediateField.adjoin E ({x} : Set L) := y / pb.gen ^ c
  have hσz : σ z = z := by
    dsimp [z]
    rw [map_div₀, map_pow, hσy, hσ_gen]
    dsimp [x']
    rw [mul_pow, mul_div_mul_left _ _ (pow_ne_zero c (hζF.ne_zero hp.ne_zero))]
  -- Expand z in pb.basis and use σ z = z to show all i > 0 coefficients vanish.
  have hcoeff_zero : ∀ i : Fin pb.dim, i.val ≠ 0 → pb.basis.repr z i = 0 := by
    intro i hi
    have hz_sum : z = ∑ j : Fin pb.dim, (pb.basis.repr z j) • pb.basis j :=
      (pb.basis.sum_repr z).symm
    have hσ_basis : ∀ j : Fin pb.dim, σ (pb.basis j) = (ζ ^ j.val) • pb.basis j := by
      intro j
      rw [pb.basis_eq_pow, map_pow, hσ_gen]
      dsimp [x']
      rw [mul_pow, ← map_pow, Algebra.smul_def]
    have hσz_sum : σ z = ∑ j : Fin pb.dim, (pb.basis.repr z j * ζ ^ j.val) • pb.basis j := by
      conv_lhs => rw [hz_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, hσ_basis j, smul_smul]
    have hrepr : pb.basis.repr (σ z) i = pb.basis.repr z i * ζ ^ i.val := by
      rw [hσz_sum, map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
      · rw [map_smul, Finsupp.smul_apply, pb.basis.repr_self, Finsupp.single_eq_same, smul_eq_mul,
          mul_one]
      · intro j _ hji
        rw [map_smul, Finsupp.smul_apply, pb.basis.repr_self, Finsupp.single_eq_of_ne hji.symm,
          smul_zero]
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
    rw [hσz] at hrepr
    have hsub : pb.basis.repr z i * (1 - ζ ^ i.val) = 0 := by
      have : pb.basis.repr z i - pb.basis.repr z i * ζ ^ i.val = 0 := by
        rw [← hrepr, sub_self]
      simpa [mul_sub, mul_one] using this
    have hne1 : 1 - ζ ^ i.val ≠ 0 := by
      apply sub_ne_zero.mpr
      exact (hζ.pow_ne_one_of_pos_of_lt hi (hpb_dim ▸ i.isLt)).symm
    exact (mul_eq_zero.mp hsub).resolve_right hne1
  let i0 : Fin pb.dim := ⟨0, hpb_dim ▸ hp.pos⟩
  let z₀ : E := pb.basis.repr z i0
  have hz_eq : z = algebraMap E (IntermediateField.adjoin E ({x} : Set L)) z₀ := by
    rw [← pb.basis.sum_repr z, Finset.sum_eq_single i0]
    · rw [pb.basis_eq_pow]
      change z₀ • pb.gen ^ 0 = algebraMap E _ z₀
      rw [pow_zero, Algebra.smul_def, mul_one]
    · intro j _ hji0
      have hj0 : j.val ≠ 0 := fun h0 => hji0 (Fin.ext h0)
      rw [hcoeff_zero j hj0, zero_smul]
    · intro hnot; exact absurd (Finset.mem_univ i0) hnot
  refine ⟨c, z₀, ?_⟩
  apply (algebraMap E (IntermediateField.adjoin E ({x} : Set L))).injective
  have hy_eq : y = z * pb.gen ^ c := (div_mul_cancel₀ y (pow_ne_zero c hgen_ne)).symm
  rw [← hy_pow, hy_eq, mul_pow, hz_eq, ← pow_mul, mul_comm c p, pow_mul, hpb_gen_pow,
    ← map_pow (algebraMap E _), ← map_pow (algebraMap E _), ← map_mul, mul_comm]

/-- Adjoining `x` over `K'(s)` has the same carrier as `K'(insert x s)`. -/
private lemma adjoin_step_eq_insert {K' L : Type*} [Field K'] [Field L] [Algebra K' L]
    (s : Set L) (x : L) :
    IntermediateField.restrictScalars K'
      (IntermediateField.adjoin (IntermediateField.adjoin K' s) ({x} : Set L)) =
      IntermediateField.adjoin K' (insert x s) := by
  apply le_antisymm
  · let F := IntermediateField.adjoin K' (insert x s)
    let F' : IntermediateField (IntermediateField.adjoin K' s) L :=
      { carrier := F
        mul_mem' := F.mul_mem'
        add_mem' := F.add_mem'
        inv_mem' := F.inv_mem'
        algebraMap_mem' := fun e => IntermediateField.adjoin.mono K' _ _ (Set.subset_insert x s) e.2 }
    have hle : IntermediateField.adjoin (IntermediateField.adjoin K' s) ({x} : Set L) ≤ F' := by
      rw [IntermediateField.adjoin_le_iff]
      intro z hz
      rw [Set.mem_singleton_iff.mp hz]
      exact IntermediateField.subset_adjoin K' (insert x s) (Set.mem_insert x s)
    intro y hy
    exact hle hy
  · rw [IntermediateField.adjoin_le_iff]
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hzs
    · exact IntermediateField.subset_adjoin (IntermediateField.adjoin K' s) ({z} : Set L)
        (Set.mem_singleton z)
    · exact IntermediateField.algebraMap_mem
        (IntermediateField.adjoin (IntermediateField.adjoin K' s) ({x} : Set L))
        (⟨z, IntermediateField.subset_adjoin K' s hzs⟩ : IntermediateField.adjoin K' s)

/-- Inductive Kummer tower dimension theorem: if `a₀, …, a_{n-1} ∈ K'` have diagonal valuations
`v_i(a_i) = exp(-1)` and off-diagonal valuations `v_i(a_j) = 1`, then adjoining their `p`-th
roots `x_i ∈ L` gives a subextension of `K'`-degree `p ^ n`. -/
private lemma kummer_tower_finrank {K' L : Type*} [Field K'] [Field L] [Algebra K' L]
    [FiniteDimensional K' L]
    (p : ℕ) (hp : p.Prime) (ζ : K') (hζ : IsPrimitiveRoot ζ p)
    (n : ℕ) (a : Fin n → K') (x : Fin n → L)
    (hx : ∀ i : Fin n, x i ^ p = algebraMap K' L (a i))
    (v : Fin n → Valuation K' (WithZero (Multiplicative ℤ)))
    (hv_diag : ∀ i : Fin n, v i (a i) = WithZero.exp (-1 : ℤ))
    (hv_off : ∀ i j : Fin n, i ≠ j → v i (a j) = 1) :
    Module.finrank K' (IntermediateField.adjoin K' (Set.range x)) = p ^ n := by
  classical
  let E : ℕ → IntermediateField K' L :=
    fun k => IntermediateField.adjoin K' {y : L | ∃ i : Fin n, i.val < k ∧ y = x i}
  suffices hind : ∀ k : ℕ, k ≤ n →
      Module.finrank K' (E k) = p ^ k ∧
      ∀ b : K', b ≠ 0 → (∃ y ∈ E k, y ^ p = algebraMap K' L b) →
        ∃ (c : Fin n → ℕ) (w : K'),
          b = (∏ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), a i ^ c i) * w ^ p by
    have htop := (hind n le_rfl).1
    have hset : {y : L | ∃ i : Fin n, i.val < n ∧ y = x i} = Set.range x := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_range]
      exact ⟨fun ⟨i, _, h⟩ => ⟨i, h.symm⟩, fun ⟨i, h⟩ => ⟨i, i.isLt, h.symm⟩⟩
    have hE_eq : E n = IntermediateField.adjoin K' (Set.range x) :=
      congrArg (IntermediateField.adjoin K') hset
    rw [← htop]
    exact (IntermediateField.equivOfEq hE_eq).toLinearEquiv.finrank_eq.symm
  intro k
  induction k with
  | zero =>
    intro _
    have hE0 : E 0 = ⊥ := by
      dsimp [E]
      have hemp : {y : L | ∃ i : Fin n, i.val < 0 ∧ y = x i} = ∅ := by
        ext y; simp
      rw [hemp, IntermediateField.adjoin_empty]
    refine ⟨?_, ?_⟩
    · rw [hE0, IntermediateField.finrank_bot, pow_zero]
    · intro b _ ⟨y, hy, hypow⟩
      rw [hE0, IntermediateField.mem_bot] at hy
      obtain ⟨w, rfl⟩ := hy
      refine ⟨fun _ => 0, w, ?_⟩
      have hemp : Finset.univ.filter (fun i : Fin n => i.val < 0) = ∅ := by
        ext i; simp
      rw [hemp, Finset.prod_empty, one_mul]
      exact (algebraMap K' L).injective (by rw [map_pow, hypow])
  | succ k ih =>
    intro hkn
    obtain ⟨ih_dim, ih_kummer⟩ := ih (Nat.le_of_succ_le hkn)
    let ik : Fin n := ⟨k, hkn⟩
    have ha_ne : a ik ≠ 0 := by
      intro h0
      have hv0 := hv_diag ik
      rw [h0, map_zero] at hv0
      exact WithZero.zero_ne_coe hv0
    have ha_not_pow : ∀ y : E k, y ^ p ≠ algebraMap K' (E k) (a ik) := by
      intro y hy
      have hyL : (y : L) ^ p = algebraMap K' L (a ik) := congrArg Subtype.val hy
      obtain ⟨c, w, hw⟩ := ih_kummer (a ik) ha_ne ⟨(y : L), y.2, hyL⟩
      have hval := congrArg (v ik) hw
      rw [hv_diag ik, map_mul, map_prod, map_pow] at hval
      have hprod1 : ∏ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k),
          v ik (a i ^ c i) = 1 := by
        apply Finset.prod_eq_one
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hne : ik ≠ i := fun heq => by
          have : k = i.val := congrArg Fin.val heq
          omega
        rw [map_pow, hv_off ik i hne, one_pow]
      rw [hprod1, one_mul] at hval
      have hvw_ne : v ik w ≠ 0 := by
        intro h0
        rw [h0, zero_pow hp.ne_zero] at hval
        exact WithZero.zero_ne_coe hval.symm
      obtain ⟨u, hu⟩ := WithZero.ne_zero_iff_exists.mp hvw_ne
      rw [← hu] at hval
      have hexp : WithZero.exp (-1 : ℤ) = WithZero.exp ((p : ℤ) * Multiplicative.toAdd u) := by
        have hu_exp : (u : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd u) := rfl
        rw [hval, hu_exp, ← WithZero.exp_nsmul, nsmul_eq_mul]
      have hint : (-1 : ℤ) = (p : ℤ) * Multiplicative.toAdd u :=
        WithZero.exp_injective hexp
      have hp_dvd_one : (p : ℤ) ∣ 1 := ⟨-Multiplicative.toAdd u, by linarith⟩
      exact hp.ne_one (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hp_dvd_one))
    have hζEk : IsPrimitiveRoot (algebraMap K' (E k) ζ) p :=
      hζ.map_of_injective (algebraMap K' (E k)).injective
    have hxik : x ik ^ p = algebraMap (E k) L (algebraMap K' (E k) (a ik)) := hx ik
    obtain ⟨hstep_dim, hstep_kummer⟩ :=
      cyclic_kummer_step p hp (algebraMap K' (E k) ζ) hζEk (algebraMap K' (E k) (a ik))
        ha_not_pow (x ik) hxik
    have hset_succ : insert (x ik) {y : L | ∃ i : Fin n, i.val < k ∧ y = x i} =
        {y : L | ∃ i : Fin n, i.val < k + 1 ∧ y = x i} := by
      ext y
      simp only [Set.mem_insert_iff, Set.mem_ofPred_eq]
      constructor
      · rintro (rfl | ⟨i, hi, rfl⟩)
        · exact ⟨ik, Nat.lt_succ_self k, rfl⟩
        · exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        by_cases hik : i.val < k
        · exact Or.inr ⟨i, hik, rfl⟩
        · have heq : i = ik := Fin.ext (by change i.val = k; omega)
          exact Or.inl (by rw [heq])
    have hE_eq : IntermediateField.restrictScalars K'
        (IntermediateField.adjoin (E k) ({x ik} : Set L)) = E (k + 1) := by
      dsimp [E]
      rw [adjoin_step_eq_insert, hset_succ]
    have hE_mem : ∀ y : L,
        y ∈ IntermediateField.adjoin (E k) ({x ik} : Set L) ↔ y ∈ E (k + 1) := fun y => by
      rw [← hE_eq]
      rfl
    refine ⟨?_, ?_⟩
    · have hmul := Module.finrank_mul_finrank K' (E k)
        (IntermediateField.adjoin (E k) ({x ik} : Set L))
      rw [ih_dim, hstep_dim, ← pow_succ] at hmul
      have hdim_eq : Module.finrank K' (E (k + 1)) =
          Module.finrank K' (IntermediateField.adjoin (E k) ({x ik} : Set L)) := by
        have e := (IntermediateField.equivOfEq hE_eq).toLinearEquiv
        exact e.finrank_eq.symm
      rw [hdim_eq, ← hmul]
    · intro b hb_ne ⟨y, hy, hypow⟩
      have hy' : y ∈ IntermediateField.adjoin (E k) ({x ik} : Set L) := (hE_mem y).mpr hy
      have hb_Ek : algebraMap K' (E k) b ≠ 0 :=
        (map_ne_zero_iff (algebraMap K' (E k)) (algebraMap K' (E k)).injective).mpr hb_ne
      obtain ⟨ck, z, hz⟩ := hstep_kummer (algebraMap K' (E k) b) hb_Ek ⟨y, hy', hypow⟩
      have hquot_ne : b / a ik ^ ck ≠ 0 := div_ne_zero hb_ne (pow_ne_zero ck ha_ne)
      have hzL_pow : (z : L) ^ p = algebraMap K' L (b / a ik ^ ck) := by
        have h1 : (algebraMap K' (E k) b : L) =
            (algebraMap K' (E k) (a ik) : L) ^ ck * (z : L) ^ p := by
          have := congrArg Subtype.val hz
          simpa using this
        have haL_ne : algebraMap K' L (a ik) ^ ck ≠ 0 :=
          pow_ne_zero ck ((map_ne_zero_iff (algebraMap K' L) (algebraMap K' L).injective).mpr ha_ne)
        rw [map_div₀, map_pow]
        exact eq_div_of_mul_eq haL_ne (by rw [mul_comm]; exact h1.symm)
      obtain ⟨c, w, hw⟩ := ih_kummer (b / a ik ^ ck) hquot_ne ⟨(z : L), z.2, hzL_pow⟩
      let c' : Fin n → ℕ := fun i => if i = ik then ck else c i
      refine ⟨c', w, ?_⟩
      have hfilt : Finset.univ.filter (fun i : Fin n => i.val < k + 1) =
          insert ik (Finset.univ.filter (fun i : Fin n => i.val < k)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hi
          by_cases h : i.val < k
          · exact Or.inr h
          · exact Or.inl (Fin.ext (by change i.val = k; omega))
        · rintro (rfl | hi)
          · exact Nat.lt_succ_self k
          · exact Nat.lt_succ_of_lt hi
      have hik_nmem : ik ∉ Finset.univ.filter (fun i : Fin n => i.val < k) := by
        simp [ik]
      rw [hfilt, Finset.prod_insert hik_nmem]
      have hprod_eq : ∏ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), a i ^ c' i =
          ∏ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), a i ^ c i := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have hne : i ≠ ik := fun h => hik_nmem (h ▸ hi)
        simp [c', hne]
      rw [hprod_eq]
      have hc'ik : c' ik = ck := by simp [c']
      rw [hc'ik]
      have hb_eq : b = a ik ^ ck * (b / a ik ^ ck) :=
        (mul_div_cancel₀ b (pow_ne_zero ck ha_ne)).symm
      rw [hb_eq, hw, mul_assoc]

end CapelliAndKummerTower

section GaloisDescentAndMainTheorem

/-- Uniqueness of `Algebra ℚ K` on any field `K` (needed to unify `DivisionRing.toRatAlgebra`
with an arbitrary `Algebra ℚ K` instance). -/
private lemma algebra_rat_eq {K : Type*} [Field K] (i₁ i₂ : Algebra ℚ K) : i₁ = i₂ := by
  have h1 : ∀ q : ℚ, @algebraMap ℚ K _ _ i₁ q = @algebraMap ℚ K _ _ i₂ q := fun q => by
    have hrh : (@algebraMap ℚ K _ _ i₁) = (@algebraMap ℚ K _ _ i₂) :=
      RingHom.ext_rat _ _
    exact congrArg (fun f => f q) hrh
  exact Algebra.algebra_ext i₁ i₂ h1

/-- Transfer a `Valuation K'` along a ring equivalence `e : K' ≃+* E`. -/
private noncomputable def transferValuation {K' E : Type*} [Field K'] [Field E]
    (e : K' ≃+* E) (v : Valuation K' (WithZero (Multiplicative ℤ))) :
    Valuation E (WithZero (Multiplicative ℤ)) where
  toFun y := v (e.symm y)
  map_zero' := by simp
  map_one' := by simp
  map_mul' a b := by simp
  map_add_le_max' a b := by simp

/-- Uniqueness of `Module ℚ M` on any `AddCommGroup M`. -/
private lemma module_rat_eq {M : Type*} [AddCommGroup M] (m₁ m₂ : Module ℚ M) : m₁ = m₂ := by
  ext q x
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have h1 : @HSMul.hSMul ℚ M M (@instHSMul ℚ M m₁.toSMul) (q.den : ℚ)
      (@HSMul.hSMul ℚ M M (@instHSMul ℚ M m₁.toSMul) q x) =
      @HSMul.hSMul ℚ M M (@instHSMul ℚ M m₁.toSMul) (q.den : ℚ)
      (@HSMul.hSMul ℚ M M (@instHSMul ℚ M m₂.toSMul) q x) := by
    have hmul : (q.den : ℚ) * q = (q.num : ℚ) := by
      rw [mul_comm]; exact Rat.mul_den_eq_num q
    have hnat : ∀ (n : ℕ) (y : M),
        @HSMul.hSMul ℚ M M (@instHSMul ℚ M m₁.toSMul) (n : ℚ) y =
        @HSMul.hSMul ℚ M M (@instHSMul ℚ M m₂.toSMul) (n : ℚ) y := fun n y => by
      have hL : @HSMul.hSMul ℚ M M (@instHSMul ℚ M m₁.toSMul) (n : ℚ) y = n • y :=
        @Nat.cast_smul_eq_nsmul ℚ M _ _ m₁ n y
      have hR : @HSMul.hSMul ℚ M M (@instHSMul ℚ M m₂.toSMul) (n : ℚ) y = n • y :=
        @Nat.cast_smul_eq_nsmul ℚ M _ _ m₂ n y
      exact hL.trans hR.symm
    have hint : ∀ (k : ℤ) (y : M),
        @HSMul.hSMul ℚ M M (@instHSMul ℚ M m₁.toSMul) (k : ℚ) y =
        @HSMul.hSMul ℚ M M (@instHSMul ℚ M m₂.toSMul) (k : ℚ) y := fun k y => by
      have hL : @HSMul.hSMul ℚ M M (@instHSMul ℚ M m₁.toSMul) (k : ℚ) y = k • y :=
        @Int.cast_smul_eq_zsmul ℚ M _ _ m₁ k y
      have hR : @HSMul.hSMul ℚ M M (@instHSMul ℚ M m₂.toSMul) (k : ℚ) y = k • y :=
        @Int.cast_smul_eq_zsmul ℚ M _ _ m₂ k y
      exact hL.trans hR.symm
    have hL : @HSMul.hSMul ℚ M M (@instHSMul ℚ M m₁.toSMul) (q.den : ℚ)
        (@HSMul.hSMul ℚ M M (@instHSMul ℚ M m₁.toSMul) q x) =
        @HSMul.hSMul ℚ M M (@instHSMul ℚ M m₁.toSMul) (q.num : ℚ) x := by
      let _ : Module ℚ M := m₁
      rw [← mul_smul, hmul]
    have hR : @HSMul.hSMul ℚ M M (@instHSMul ℚ M m₂.toSMul) (q.den : ℚ)
        (@HSMul.hSMul ℚ M M (@instHSMul ℚ M m₂.toSMul) q x) =
        @HSMul.hSMul ℚ M M (@instHSMul ℚ M m₂.toSMul) (q.num : ℚ) x := by
      let _ : Module ℚ M := m₂
      rw [← mul_smul, hmul]
    rw [hL, hnat, hR, hint]
  let _ : Module ℚ M := m₁
  exact smul_right_injective M hden_ne h1

/-- Any intermediate field of a finite-dimensional `ℚ`-field extension is finite-dimensional
over `ℚ` for any `Module ℚ` instance on it. -/
private lemma intermediateField_finiteDimensional {K' : Type*} [Field K'] [Algebra ℚ K']
    [FiniteDimensional ℚ K'] (E : IntermediateField ℚ K') (mE : Module ℚ E) :
    @FiniteDimensional ℚ E _ _ mE := by
  have hbase : @FiniteDimensional ℚ E _ _ E.module' := by
    clear mE
    exact FiniteDimensional.of_injective E.toSubmodule.subtype Subtype.val_injective
  cases module_rat_eq E.module' mE
  exact hbase

/-- Canonical `ℚ`-algebra isomorphism between `K'` and `ι.fieldRange` for an embedding `ι`. -/
private noncomputable def algEquivFieldRange {K' L : Type*} [Field K'] [Field L]
    [Algebra ℚ K'] [Algebra ℚ L] (ι : K' →ₐ[ℚ] L) : K' ≃ₐ[ℚ] ι.fieldRange := by
  let f : K' →ₐ[ℚ] ι.fieldRange :=
    { toFun := fun x => ⟨ι x, ⟨x, rfl⟩⟩
      map_one' := Subtype.ext (map_one ι)
      map_mul' := fun x y => Subtype.ext (map_mul ι x y)
      map_zero' := Subtype.ext (map_zero ι)
      map_add' := fun x y => Subtype.ext (map_add ι x y)
      commutes' := fun q => Subtype.ext (by
        change ι (algebraMap ℚ K' q) = ((algebraMap ℚ ι.fieldRange q : ι.fieldRange) : L)
        rw [ι.commutes q]
        let emb : ι.fieldRange →+* L := Subfield.subtype ι.fieldRange.toSubfield
        have hrh : (algebraMap ℚ L) = emb.comp (algebraMap ℚ ι.fieldRange) :=
          RingHom.ext_rat _ _
        exact congrArg (fun g => g q) hrh) }
  have hbij : Function.Bijective f := by
    refine ⟨fun x y hxy => ι.injective (congrArg Subtype.val hxy), ?_⟩
    rintro ⟨_, x, rfl⟩
    exact ⟨x, rfl⟩
  exact AlgEquiv.ofBijective f hbij

/-- Given opaque finite Galois extensions `K₀ ⊆ K' ⊆ L` over `ℚ` with a Kummer system `x_g`
and controlled valuations, construct a Galois intermediate field `L₀ / ℚ` whose Galois group
is isomorphic to `Multiplicative (ZMod p) ≀ᵣ Gal(K₀ / ℚ)`. -/
private lemma kummer_galois_descent
    (K' L : Type) [Field K'] [Field L] [Algebra ℚ K'] [Algebra ℚ L]
    [FiniteDimensional ℚ K'] [FiniteDimensional ℚ L] [IsGalois ℚ K'] [IsGalois ℚ L]
    (K₀ : IntermediateField ℚ K') [Normal ℚ K₀]
    (p : ℕ) [Fact p.Prime] (ζ : K') (hζ : IsPrimitiveRoot ζ p)
    (ι : K' →ₐ[ℚ] L)
    (α : K') (hα_ne : α ≠ 0)
    (ω : Gal(K'/ℚ) →* (ZMod p)ˣ)
    (hω_apply : ∀ σ : Gal(K'/ℚ), σ ζ = ζ ^ ((ω σ : ZMod p).val))
    (hω_inj_H : ∀ σ ∈ K₀.fixingSubgroup, ω σ = 1 → σ = 1)
    (s : Gal(K₀/ℚ) → Gal(K'/ℚ))
    (hs_sec : ∀ g : Gal(K₀/ℚ), AlgEquiv.restrictNormalHom K₀ (s g) = g)
    (hα_equiv : ∀ γ ∈ K₀.fixingSubgroup,
      ∃ β : K', β ≠ 0 ∧ α ^ ((ω γ : ZMod p).val) = γ α * β ^ p)
    (v : Gal(K'/ℚ) → Valuation K' (WithZero (Multiplicative ℤ)))
    (hv_diag : ∀ σ : Gal(K'/ℚ), v σ (σ α) = WithZero.exp (-1 : ℤ))
    (hv_off : ∀ σ τ : Gal(K'/ℚ), σ⁻¹ * τ ∉ K₀.fixingSubgroup → v τ (σ α) = 1)
    (x : Gal(K₀/ℚ) → L)
    (hx_pow : ∀ g : Gal(K₀/ℚ), x g ^ p = ι (s g α))
    (hL_gen : IntermediateField.adjoin ι.fieldRange (Set.range x) = ⊤) :
    ∃ (L₀ : Type) (_ : Field L₀) (_ : Algebra ℚ L₀) (_ : FiniteDimensional ℚ L₀)
      (_ : IsGalois ℚ L₀),
      Nonempty (Gal(L₀/ℚ) ≃* RegularWreathProduct (Multiplicative (ZMod p)) Gal(K₀/ℚ)) := by
  classical
  have hp : p.Prime := Fact.out
  let _ : Finite Gal(K₀/ℚ) :=
    Finite.of_surjective (AlgEquiv.restrictNormalHom K₀) (AlgEquiv.restrictNormalHom_surjective K')
  let _ : Fintype Gal(K₀/ℚ) := Fintype.ofFinite Gal(K₀/ℚ)
  let eK' : K' ≃ₐ[ℚ] ι.fieldRange := algEquivFieldRange ι
  have heK'_coe : ∀ y : K', ((eK' y : ι.fieldRange) : L) = ι y := fun _ => rfl
  have hK'0_norm : Normal ℚ ι.fieldRange := Normal.of_algEquiv eK'
  let proj : Gal(K'/ℚ) →* Gal(K₀/ℚ) := AlgEquiv.restrictNormalHom K₀
  have hproj_surj : Function.Surjective proj := AlgEquiv.restrictNormalHom_surjective K'
  have hproj_ker : ∀ σ : Gal(K'/ℚ), proj σ = 1 ↔ σ ∈ K₀.fixingSubgroup := by
    intro σ
    rw [IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · intro h1 x hx
      have hcomm := AlgEquiv.restrictNormal_commutes σ K₀ ⟨x, hx⟩
      have hpx : proj σ ⟨x, hx⟩ = ⟨x, hx⟩ := by rw [h1]; rfl
      change ((proj σ ⟨x, hx⟩ : K₀) : K') = σ x at hcomm
      rw [hpx] at hcomm
      exact hcomm.symm
    · intro hfix
      ext x
      have hcomm := AlgEquiv.restrictNormal_commutes σ K₀ x
      change ((proj σ x : K₀) : K') = σ x.1 at hcomm
      rw [hcomm, hfix x.1 x.2]
      rfl
  -- Step 1: Compute [L : K'₀] = p ^ |Gal(K₀/ℚ)| via kummer_tower_finrank.
  let eqG : Fin (Fintype.card Gal(K₀/ℚ)) ≃ Gal(K₀/ℚ) := (Fintype.equivFin Gal(K₀/ℚ)).symm
  have hfinrank_L : Module.finrank ι.fieldRange L = p ^ Fintype.card Gal(K₀/ℚ) := by
    let a' : Fin (Fintype.card Gal(K₀/ℚ)) → ι.fieldRange := fun i => eK' (s (eqG i) α)
    let x' : Fin (Fintype.card Gal(K₀/ℚ)) → L := fun i => x (eqG i)
    let v' : Fin (Fintype.card Gal(K₀/ℚ)) → Valuation ι.fieldRange (WithZero (Multiplicative ℤ)) :=
      fun i => transferValuation eK'.toRingEquiv (v (s (eqG i)))
    have hζ' : IsPrimitiveRoot (eK' ζ) p := hζ.map_of_injective eK'.injective
    have hx' : ∀ i, x' i ^ p = algebraMap ι.fieldRange L (a' i) := fun i => hx_pow (eqG i)
    have hv'_diag : ∀ i, v' i (a' i) = WithZero.exp (-1 : ℤ) := fun i => by
      change v (s (eqG i)) (eK'.symm (eK' (s (eqG i) α))) = WithZero.exp (-1 : ℤ)
      rw [eK'.symm_apply_apply]
      exact hv_diag (s (eqG i))
    have hv'_off : ∀ i j, i ≠ j → v' i (a' j) = 1 := fun i j hij => by
      change v (s (eqG i)) (eK'.symm (eK' (s (eqG j) α))) = 1
      rw [eK'.symm_apply_apply]
      apply hv_off (s (eqG j)) (s (eqG i))
      intro hmem
      have h1 : proj ((s (eqG j))⁻¹ * s (eqG i)) = 1 := (hproj_ker _).mpr hmem
      rw [map_mul, map_inv, hs_sec, hs_sec, inv_mul_eq_one] at h1
      exact hij (eqG.injective h1.symm)
    have hdim := kummer_tower_finrank p hp (eK' ζ) hζ' (Fintype.card Gal(K₀/ℚ)) a' x' hx' v'
      hv'_diag hv'_off
    have hrange : Set.range x' = Set.range x := by
      ext y
      simp only [Set.mem_range, x']
      exact ⟨fun ⟨i, h⟩ => ⟨eqG i, h⟩, fun ⟨g, h⟩ => ⟨eqG.symm g, by simpa using h⟩⟩
    have htop : IntermediateField.adjoin ι.fieldRange (Set.range x') = ⊤ := by
      rw [hrange, hL_gen]
    have hdim_top : Module.finrank ι.fieldRange
        (IntermediateField.adjoin ι.fieldRange (Set.range x')) =
        Module.finrank ι.fieldRange L := by
      rw [htop]
      exact IntermediateField.finrank_top'
    rw [← hdim_top, hdim]
  -- Step 2: Restriction res : Gal(L/ℚ) →* Gal(K'/ℚ) and kernel N = K'₀.fixingSubgroup.
  let res : Gal(L/ℚ) →* Gal(K'/ℚ) :=
    (AlgEquiv.autCongr eK'.symm).toMonoidHom.comp (AlgEquiv.restrictNormalHom ι.fieldRange)
  have hres_surj : Function.Surjective res :=
    (AlgEquiv.autCongr eK'.symm).surjective.comp (AlgEquiv.restrictNormalHom_surjective L)
  have hres_apply : ∀ (σL : Gal(L/ℚ)) (y : K'), σL (ι y) = ι (res σL y) := by
    intro σL y
    have h1 : ((AlgEquiv.restrictNormalHom ι.fieldRange σL (eK' y) : ι.fieldRange) : L) =
        σL ((eK' y : ι.fieldRange) : L) :=
      AlgEquiv.restrictNormal_commutes σL ι.fieldRange (eK' y)
    have h2 : res σL y = eK'.symm (AlgEquiv.restrictNormalHom ι.fieldRange σL (eK' y)) := by
      change (AlgEquiv.autCongr eK'.symm (AlgEquiv.restrictNormalHom ι.fieldRange σL)) y = _
      simp [AlgEquiv.autCongr_apply]
    rw [← heK'_coe, ← h1, h2, ← heK'_coe, eK'.apply_symm_apply]
  let N : Subgroup Gal(L/ℚ) := ι.fieldRange.fixingSubgroup
  have hres_ker : ∀ σL : Gal(L/ℚ), res σL = 1 ↔ σL ∈ N := by
    intro σL
    constructor
    · intro h1
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro z hz
      obtain ⟨y, rfl⟩ := hz
      change σL (ι y) = ι y
      rw [hres_apply, h1, AlgEquiv.one_apply]
    · intro hN
      ext y
      apply ι.injective
      change ι (res σL y) = ι ((1 : Gal(K'/ℚ)) y)
      rw [← hres_apply, AlgEquiv.one_apply]
      exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hN (ι y) ⟨y, rfl⟩
  have hN_card : Nat.card N = p ^ Fintype.card Gal(K₀/ℚ) := by
    have h1 : Nat.card N = Nat.card Gal(L/ι.fieldRange) :=
      Nat.card_congr (IntermediateField.fixingSubgroupEquiv ι.fieldRange).toEquiv
    rw [h1, IsGalois.card_aut_eq_finrank, hfinrank_L]
  -- Step 3: Rescaled Kummer isomorphism F : N ≃* (Gal(K₀/ℚ) → Multiplicative (ZMod p)).
  have hζL : IsPrimitiveRoot (ι ζ) p := hζ.map_of_injective ι.injective
  have hx_ne : ∀ g : Gal(K₀/ℚ), x g ≠ 0 := by
    intro g h0
    have h1 : ι (s g α) = 0 := by rw [← hx_pow g, h0, zero_pow hp.ne_zero]
    have h2 : s g α = 0 := ι.injective (h1.trans (map_zero ι).symm)
    exact hα_ne ((s g).injective (h2.trans (map_zero (s g)).symm))
  have hf_ex : ∀ (τ : N) (g : Gal(K₀/ℚ)),
      ∃ k : ZMod p, τ.1 (x g) = (ι ζ) ^ k.val * x g := by
    intro τ g
    have hpow1 : (τ.1 (x g) / x g) ^ p = 1 := by
      rw [div_pow, ← map_pow, hx_pow g, hres_apply, (hres_ker τ.1).mpr τ.2, AlgEquiv.one_apply,
        ← hx_pow g, div_self (pow_ne_zero p (hx_ne g))]
    obtain ⟨k, hk_lt, hk_eq⟩ := hζL.eq_pow_of_pow_eq_one hpow1
    refine ⟨(k : ZMod p), ?_⟩
    rw [ZMod.val_natCast_of_lt hk_lt, hk_eq, div_mul_cancel₀ _ (hx_ne g)]
  choose f hf using hf_ex
  have hpow_zmod : ∀ (k₁ k₂ : ZMod p),
      (ι ζ) ^ k₁.val = (ι ζ) ^ k₂.val → k₁ = k₂ := fun k₁ k₂ h =>
    ZMod.val_injective p (hζL.pow_inj (ZMod.val_lt k₁) (ZMod.val_lt k₂) h)
  have hζ_pow_add : ∀ (k₁ k₂ : ZMod p),
      (ι ζ) ^ (k₁ + k₂).val = (ι ζ) ^ k₁.val * (ι ζ) ^ k₂.val := by
    intro k₁ k₂
    rw [← pow_add, ZMod.val_add]
    conv_rhs =>
      rw [← Nat.mod_add_div (k₁.val + k₂.val) p, pow_add, pow_mul, hζL.pow_eq_one, one_pow,
        mul_one]
  have hζ_pow_mul : ∀ (k₁ k₂ : ZMod p),
      ((ι ζ) ^ k₁.val) ^ k₂.val = (ι ζ) ^ (k₁ * k₂).val := by
    intro k₁ k₂
    rw [← pow_mul, ZMod.val_mul]
    conv_lhs =>
      rw [← Nat.mod_add_div (k₁.val * k₂.val) p, pow_add, pow_mul, hζL.pow_eq_one, one_pow,
        mul_one]
  have hf_mul : ∀ (τ₁ τ₂ : N) (g : Gal(K₀/ℚ)), f (τ₁ * τ₂) g = f τ₁ g + f τ₂ g := by
    intro τ₁ τ₂ g
    apply hpow_zmod
    apply mul_right_cancel₀ (hx_ne g)
    rw [← hf (τ₁ * τ₂) g, hζ_pow_add]
    change τ₁.1 (τ₂.1 (x g)) = (ι ζ) ^ (f τ₁ g).val * (ι ζ) ^ (f τ₂ g).val * x g
    rw [hf τ₂ g, map_mul, map_pow, hres_apply, (hres_ker τ₁.1).mpr τ₁.2, AlgEquiv.one_apply,
      hf τ₁ g]
    ring
  let Fhom : N →* (Gal(K₀/ℚ) → Multiplicative (ZMod p)) :=
    { toFun := fun τ g => Multiplicative.ofAdd (((ω (s g) : ZMod p)⁻¹) * f τ g)
      map_one' := by
        funext g
        have hf1 : f 1 g = 0 := by
          apply hpow_zmod
          apply mul_right_cancel₀ (hx_ne g)
          rw [← hf 1 g]
          change (1 : Gal(L/ℚ)) (x g) = (ι ζ) ^ (0 : ZMod p).val * x g
          simp
        change Multiplicative.ofAdd (((ω (s g) : ZMod p)⁻¹) * f 1 g) = 1
        rw [hf1, mul_zero]
        rfl
      map_mul' := fun τ₁ τ₂ => by
        funext g
        change Multiplicative.ofAdd (((ω (s g) : ZMod p)⁻¹) * f (τ₁ * τ₂) g) =
          Multiplicative.ofAdd (((ω (s g) : ZMod p)⁻¹) * f τ₁ g) *
          Multiplicative.ofAdd (((ω (s g) : ZMod p)⁻¹) * f τ₂ g)
        rw [hf_mul, mul_add]
        rfl }
  have hF_inj : Function.Injective Fhom := by
    rw [injective_iff_map_eq_one]
    intro τ hτ
    have hf0 : ∀ g : Gal(K₀/ℚ), f τ g = 0 := by
      intro g
      have hg : ((ω (s g) : ZMod p)⁻¹) * f τ g = 0 :=
        Multiplicative.ofAdd.injective (congrFun hτ g)
      have hunit : ((ω (s g) : ZMod p)⁻¹) ≠ 0 := inv_ne_zero (Units.ne_zero _)
      exact (mul_eq_zero.mp hg).resolve_left hunit
    apply Subtype.ext
    let Fix : IntermediateField ι.fieldRange L :=
      { carrier := {y : L | τ.1 y = y}
        mul_mem' := fun hx hy => by change τ.1 (_ * _) = _; rw [map_mul, hx, hy]
        add_mem' := fun hx hy => by change τ.1 (_ + _) = _; rw [map_add, hx, hy]
        inv_mem' := fun _ hx => by change τ.1 _⁻¹ = _; rw [map_inv₀, hx]
        algebraMap_mem' := fun e => (IntermediateField.mem_fixingSubgroup_iff _ _).mp τ.2 e.1 e.2 }
    have hle : IntermediateField.adjoin ι.fieldRange (Set.range x) ≤ Fix := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨g, rfl⟩
      change τ.1 (x g) = x g
      rw [hf τ g, hf0 g, ZMod.val_zero, pow_zero, one_mul]
    rw [hL_gen, top_le_iff] at hle
    ext y
    have hy : y ∈ Fix := hle ▸ IntermediateField.mem_top
    exact hy
  have hF_bij : Function.Bijective Fhom := by
    let _ : Fintype N := Fintype.ofFinite N
    have hcard : Fintype.card N = Fintype.card (Gal(K₀/ℚ) → Multiplicative (ZMod p)) := by
      rw [← Nat.card_eq_fintype_card, hN_card, Fintype.card_fun,
        Fintype.card_of_bijective Multiplicative.toAdd.bijective, ZMod.card]
    exact (Fintype.bijective_iff_injective_and_card Fhom).mpr ⟨hF_inj, hcard⟩
  let F : N ≃* (Gal(K₀/ℚ) → Multiplicative (ZMod p)) := MulEquiv.ofBijective Fhom hF_bij
  -- Step 4: Conjugation equivariance of F under Gal(L/ℚ).
  have hN_norm : N.Normal := by
    refine ⟨fun τ hτ σL => ?_⟩
    rw [← hres_ker, map_mul, map_mul, map_inv, (hres_ker τ).mpr hτ, mul_one, mul_inv_cancel]
  have hconj : ∀ (σL : Gal(L/ℚ)) (τ : N) (g : Gal(K₀/ℚ)),
      F ⟨σL * τ.1 * σL⁻¹, hN_norm.conj_mem τ.1 τ.2 σL⟩ g =
        F τ ((proj (res σL))⁻¹ * g) := by
    intro σL τ g'
    let σ : Gal(K'/ℚ) := res σL
    let g : Gal(K₀/ℚ) := (proj σ)⁻¹ * g'
    have hg'_eq : proj σ * g = g' := mul_inv_cancel_left (proj σ) g'
    let γ : Gal(K'/ℚ) := (s g')⁻¹ * σ * s g
    have hγH : γ ∈ K₀.fixingSubgroup := by
      rw [← hproj_ker]
      dsimp [γ]
      rw [map_mul, map_mul, map_inv, hs_sec, hs_sec, mul_assoc, hg'_eq, inv_mul_cancel]
    obtain ⟨β, hβ_ne, hβα⟩ := hα_equiv γ hγH
    have hσx_pow : (σL (x g) * ι (s g' β)) ^ p = (x g' ^ ((ω γ : ZMod p).val)) ^ p := by
      rw [mul_pow, ← map_pow, hx_pow g, hres_apply, ← map_pow, ← map_mul, ← pow_mul,
        mul_comm _ p, pow_mul, hx_pow g', ← map_pow]
      have h1 : σ (s g α) = s g' (γ α) := by
        dsimp [γ]
        change (σ * s g) α = (s g' * ((s g')⁻¹ * σ * s g)) α
        rw [← mul_assoc (s g'), ← mul_assoc (s g'), mul_inv_cancel, one_mul]
      rw [h1, ← map_mul, ← map_pow, ← hβα, map_pow]
    have hβL_ne : ι (s g' β) ≠ 0 := by
      intro h0
      exact hβ_ne ((s g').injective (ι.injective (h0.trans (map_zero ι).symm) |>.trans
        (map_zero (s g')).symm))
    have hxg'_pow_ne : x g' ^ ((ω γ : ZMod p).val) ≠ 0 := pow_ne_zero _ (hx_ne g')
    have hdiv_pow : (σL (x g) * ι (s g' β) / x g' ^ ((ω γ : ZMod p).val)) ^ p = 1 := by
      rw [div_pow, hσx_pow, div_self (pow_ne_zero p hxg'_pow_ne)]
    obtain ⟨k, _hk_lt, hk_eq⟩ := hζL.eq_pow_of_pow_eq_one hdiv_pow
    let c : K' := ζ ^ k / s g' β
    have hσx_eq : σL (x g) = ι c * x g' ^ ((ω γ : ZMod p).val) := by
      have h1 : σL (x g) * ι (s g' β) = (ι ζ) ^ k * x g' ^ ((ω γ : ZMod p).val) := by
        rw [hk_eq, div_mul_cancel₀ _ hxg'_pow_ne]
      dsimp [c]
      rw [map_div₀, map_pow, div_mul_eq_mul_div]
      exact eq_div_of_mul_eq hβL_ne h1
    let τ' : N := ⟨σL * τ.1 * σL⁻¹, hN_norm.conj_mem τ.1 τ.2 σL⟩
    have hway1 : τ'.1 (σL (x g)) =
        (ι ζ) ^ ((ω σ : ZMod p) * f τ g).val * σL (x g) := by
      have hτ'σ : τ'.1 (σL (x g)) = σL (τ.1 (x g)) := by
        change (σL * τ.1 * σL⁻¹) (σL (x g)) = σL (τ.1 (x g))
        simp [AlgEquiv.mul_apply]
      rw [hτ'σ, hf τ g, map_mul, map_pow, hres_apply, hω_apply σ, map_pow, hζ_pow_mul]
    have hway2 : τ'.1 (σL (x g)) =
        (ι ζ) ^ ((ω γ : ZMod p) * f τ' g').val * σL (x g) := by
      rw [hσx_eq, map_mul, map_pow, hres_apply, (hres_ker τ'.1).mpr τ'.2, AlgEquiv.one_apply,
        hf τ' g', mul_pow, hζ_pow_mul, mul_comm (f τ' g')]
      ring
    have hσx_ne : σL (x g) ≠ 0 := by
      intro h0
      exact hx_ne g (σL.injective (h0.trans (map_zero σL).symm))
    have hprod_eq : (ω γ : ZMod p) * f τ' g' = (ω σ : ZMod p) * f τ g := by
      apply hpow_zmod
      apply mul_right_cancel₀ hσx_ne
      rw [← hway1, hway2]
    have hωγ : (ω γ : ZMod p) =
        ((ω (s g') : ZMod p)⁻¹) * (ω σ : ZMod p) * (ω (s g) : ZMod p) := by
      dsimp [γ]
      rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, Units.val_inv_eq_inv_val]
    rw [hωγ] at hprod_eq
    have hF_eq : ((ω (s g') : ZMod p)⁻¹) * f τ' g' = ((ω (s g) : ZMod p)⁻¹) * f τ g := by
      have hσ_ne : (ω σ : ZMod p) ≠ 0 := Units.ne_zero _
      have hsg_ne : (ω (s g) : ZMod p) ≠ 0 := Units.ne_zero _
      have h1 : (ω σ : ZMod p) * (((ω (s g') : ZMod p)⁻¹) * (ω (s g) : ZMod p) * f τ' g') =
          (ω σ : ZMod p) * f τ g := by
        calc (ω σ : ZMod p) * (((ω (s g') : ZMod p)⁻¹) * (ω (s g) : ZMod p) * f τ' g')
            = ((ω (s g') : ZMod p)⁻¹) * (ω σ : ZMod p) * (ω (s g) : ZMod p) * f τ' g' := by ring
          _ = (ω σ : ZMod p) * f τ g := hprod_eq
      have h2 : ((ω (s g') : ZMod p)⁻¹) * (ω (s g) : ZMod p) * f τ' g' = f τ g :=
        mul_left_cancel₀ hσ_ne h1
      calc ((ω (s g') : ZMod p)⁻¹) * f τ' g'
          = ((ω (s g) : ZMod p)⁻¹) * (((ω (s g') : ZMod p)⁻¹) * (ω (s g) : ZMod p) * f τ' g') := by
            rw [mul_comm ((ω (s g') : ZMod p)⁻¹) (ω (s g) : ZMod p), mul_assoc,
              ← mul_assoc _ (ω (s g) : ZMod p), inv_mul_cancel₀ hsg_ne, one_mul]
        _ = ((ω (s g) : ZMod p)⁻¹) * f τ g := by rw [h2]
    exact congrArg Multiplicative.ofAdd hF_eq
  -- Step 5: E₀ = ker(proj ∘ res) is abelian; build normal complement R and L₀ = fixedField R.
  let πfull : Gal(L/ℚ) →* Gal(K₀/ℚ) := proj.comp res
  have hπfull_surj : Function.Surjective πfull := hproj_surj.comp hres_surj
  let E₀ : Subgroup Gal(L/ℚ) := πfull.ker
  have hE₀_norm : E₀.Normal := MonoidHom.normal_ker πfull
  have hNE₀ : N ≤ E₀ := fun τ hτ => by
    change proj (res τ) = 1
    rw [(hres_ker τ).mpr hτ, map_one]
  have hN_cent : ∀ x ∈ E₀, ∀ n ∈ N, x * n = n * x := by
    intro σL hσL n hn
    have hconj1 : F ⟨σL * n * σL⁻¹, hN_norm.conj_mem n hn σL⟩ = F ⟨n, hn⟩ := by
      funext g
      rw [hconj σL ⟨n, hn⟩ g]
      have h1 : proj (res σL) = 1 := hσL
      rw [h1, inv_one, one_mul]
    have heq := congrArg Subtype.val (F.injective hconj1)
    exact mul_inv_eq_iff_eq_mul.mp heq
  let H : Subgroup Gal(K'/ℚ) := K₀.fixingSubgroup
  have hH_cyc : IsCyclic H := by
    let φH : H →* (ZMod p)ˣ := ω.comp H.subtype
    have hφH_inj : Function.Injective φH := by
      rw [injective_iff_map_eq_one]
      intro γ hγ
      exact Subtype.ext (hω_inj_H γ.1 γ.2 hγ)
    let _ : Fintype H := Fintype.ofFinite H
    have hUnits_cyc : IsCyclic (ZMod p)ˣ := inferInstance
    let _ : IsCyclic (ZMod p)ˣ := hUnits_cyc
    exact isCyclic_of_injective φH hφH_inj
  have hE₀_gen : ∃ γ ∈ E₀, ∀ x ∈ E₀, ∃ (k : ℤ) (n : Gal(L/ℚ)), n ∈ N ∧ x = γ ^ k * n := by
    obtain ⟨γH, hγH⟩ := hH_cyc.exists_generator
    obtain ⟨γL, hγL⟩ := hres_surj γH.1
    have hγLE : γL ∈ E₀ := by
      change proj (res γL) = 1
      rw [hγL]
      exact (hproj_ker γH.1).mpr γH.2
    refine ⟨γL, hγLE, fun x hx => ?_⟩
    have hresxH : res x ∈ H := (hproj_ker (res x)).mp hx
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hγH ⟨res x, hresxH⟩)
    have hres_eq : res (γL ^ k) = res x := by
      rw [map_zpow, hγL]
      exact congrArg Subtype.val hk
    have hnN : γL ^ (-k) * x ∈ N := by
      rw [← hres_ker, map_mul, zpow_neg, map_inv, hres_eq, inv_mul_cancel]
    exact ⟨k, γL ^ (-k) * x, hnN,
      by rw [← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul]⟩
  have hE₀_comm : ∀ x ∈ E₀, ∀ y ∈ E₀, x * y = y * x :=
    comm_of_central_cyclic_quotient E₀ N hNE₀ hN_cent hE₀_gen
  let r : ℕ := Nat.card H
  have hr_dvd : r ∣ p - 1 := by
    let φH : H →* (ZMod p)ˣ := ω.comp H.subtype
    have hφH_inj : Function.Injective φH := by
      rw [injective_iff_map_eq_one]
      intro γ hγ
      exact Subtype.ext (hω_inj_H γ.1 γ.2 hγ)
    have hcard_range : Nat.card φH.range = r :=
      (Nat.card_congr (Equiv.ofInjective φH hφH_inj)).symm
    have hdvd : Nat.card φH.range ∣ Nat.card (ZMod p)ˣ := Subgroup.card_subgroup_dvd_card φH.range
    rw [hcard_range, Nat.card_eq_fintype_card, ZMod.card_units] at hdvd
    exact hdvd
  have hcop_rp : Nat.Coprime r p := by
    have h1 : Nat.Coprime (p - 1) p := by
      have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_lt.le
      rw [← hp1]
      exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    exact h1.coprime_dvd_left hr_dvd
  have hcop_rm : Nat.Coprime r (p ^ Fintype.card Gal(K₀/ℚ)) := hcop_rp.pow_right _
  have hpow_E₀ : ∀ x ∈ E₀, x ^ r ∈ N := by
    intro x hx
    rw [← hres_ker, map_pow]
    let _ : Fintype H := Fintype.ofFinite H
    have h1 : (⟨res x, (hproj_ker (res x)).mp hx⟩ : H) ^ Fintype.card H = 1 := pow_card_eq_one
    have hcardH : Fintype.card H = r := (Nat.card_eq_fintype_card).symm
    rw [hcardH] at h1
    exact congrArg Subtype.val h1
  obtain ⟨R, hR_norm, hR_le, hR_inf, hR_mul⟩ :=
    coprime_torsion_complement E₀ N hNE₀ hE₀_comm r (p ^ Fintype.card Gal(K₀/ℚ)) hN_card hcop_rm
      hpow_E₀
  -- Step 6: L₀ = fixedField R, and Gal(L₀/ℚ) ≃* Gal(L/ℚ) ⧸ R ≃* (ZMod p) ≀ᵣ Gal(K₀/ℚ).
  let _ : R.Normal := hR_norm
  let πq : (Gal(L/ℚ) ⧸ R) →* Gal(K₀/ℚ) :=
    QuotientGroup.lift R πfull (fun x hx => hR_le hx)
  have hπq_surj : Function.Surjective πq := by
    intro g
    obtain ⟨σL, hσL⟩ := hπfull_surj g
    exact ⟨QuotientGroup.mk σL, hσL⟩
  let ιq : (Gal(K₀/ℚ) → Multiplicative (ZMod p)) →* (Gal(L/ℚ) ⧸ R) :=
    (QuotientGroup.mk' R).comp (N.subtype.comp F.symm.toMonoidHom)
  have hιq_inj : Function.Injective ιq := by
    rw [injective_iff_map_eq_one]
    intro a ha
    have hmemR : (F.symm a : Gal(L/ℚ)) ∈ R := (QuotientGroup.eq_one_iff _).mp ha
    have hmem_inf : (F.symm a : Gal(L/ℚ)) ∈ R ⊓ N := ⟨hmemR, (F.symm a).2⟩
    rw [hR_inf, Subgroup.mem_bot] at hmem_inf
    have hF1 : F.symm a = 1 := Subtype.ext hmem_inf
    exact (F.symm.injective (hF1.trans (map_one F.symm).symm))
  have hker_q : ∀ q : Gal(L/ℚ) ⧸ R, πq q = 1 ↔ q ∈ ιq.range := by
    intro q
    obtain ⟨σL, rfl⟩ := QuotientGroup.mk_surjective q
    constructor
    · intro h1
      have hσE : σL ∈ E₀ := h1
      obtain ⟨a, haR, b, hbN, rfl⟩ := hR_mul σL hσE
      refine ⟨F ⟨b, hbN⟩, ?_⟩
      change QuotientGroup.mk (F.symm (F ⟨b, hbN⟩) : Gal(L/ℚ)) = QuotientGroup.mk (a * b)
      rw [F.symm_apply_apply]
      apply QuotientGroup.eq.mpr
      have : b⁻¹ * (a * b) = b⁻¹ * a * b := by rw [mul_assoc]
      rw [this]
      exact hR_norm.conj_mem' a haR b
    · rintro ⟨a, ha⟩
      rw [← ha]
      change πfull (F.symm a : Gal(L/ℚ)) = 1
      exact hNE₀ (F.symm a).2
  have hconj_q : ∀ (q : Gal(L/ℚ) ⧸ R) (a : Gal(K₀/ℚ) → Multiplicative (ZMod p)),
      q * ιq a * q⁻¹ = ιq (fun y => a ((πq q)⁻¹ * y)) := by
    intro q a
    obtain ⟨σL, rfl⟩ := QuotientGroup.mk_surjective q
    change QuotientGroup.mk (σL * (F.symm a : Gal(L/ℚ)) * σL⁻¹) =
      QuotientGroup.mk (F.symm (fun y => a ((πfull σL)⁻¹ * y)) : Gal(L/ℚ))
    congr 1
    have hFeq : F ⟨σL * (F.symm a : Gal(L/ℚ)) * σL⁻¹,
        hN_norm.conj_mem _ (F.symm a).2 σL⟩ = fun y => a ((πfull σL)⁻¹ * y) := by
      funext y
      rw [hconj σL (F.symm a) y, F.apply_symm_apply]
      rfl
    have hsub := F.injective (hFeq.trans (F.apply_symm_apply _).symm)
    exact congrArg Subtype.val hsub
  have eQuot : (Gal(L/ℚ) ⧸ R) ≃* RegularWreathProduct (Multiplicative (ZMod p)) Gal(K₀/ℚ) :=
    shapiroSplitting πq hπq_surj ιq hιq_inj hker_q hconj_q
  let eL₀ := (IsGalois.normalAutEquivQuotient R).symm.trans eQuot
  have hL₀_fd : @FiniteDimensional ℚ (IntermediateField.fixedField R) _ _
      (@Algebra.toModule ℚ _ _ _ (IntermediateField.fixedField R).algebra') :=
    intermediateField_finiteDimensional (IntermediateField.fixedField R)
      (@Algebra.toModule ℚ _ _ _ (IntermediateField.fixedField R).algebra')
  exact ⟨IntermediateField.fixedField R, (IntermediateField.fixedField R).toField,
    (IntermediateField.fixedField R).algebra', hL₀_fd,
    IsGalois.of_fixedField_normal_subgroup R, ⟨eL₀⟩⟩

/-- Descend `∏ σ : Gal(K'/ℚ), (X ^ p - C (σ α))` from `K'[X]` to `ℚ[X]`. -/
private lemma exists_kummer_poly_rat (K' : Type*) [Field K'] [Algebra ℚ K']
    [FiniteDimensional ℚ K'] [IsGalois ℚ K'] (p : ℕ) (hp : p.Prime) (α : K') :
    ∃ Q : ℚ[X], Q ≠ 0 ∧
      Q.map (algebraMap ℚ K') = ∏ σ : Gal(K'/ℚ), (X ^ p - C (σ α)) := by
  classical
  let QK : K'[X] := ∏ σ : Gal(K'/ℚ), (X ^ p - C (σ α))
  have hQK_monic : QK.Monic :=
    monic_prod_of_monic _ _ (fun _ _ => monic_X_pow_sub_C _ hp.ne_zero)
  have hQK_rat : ∀ k : ℕ, ∃ r : ℚ, QK.coeff k = algebraMap ℚ K' r := by
    intro k
    have hfix : ∀ τ : Gal(K'/ℚ), τ (QK.coeff k) = QK.coeff k := by
      intro τ
      have hτmap : QK.map (τ : K' →+* K') = QK := by
        dsimp [QK]
        rw [Polynomial.map_prod]
        have h1 : ∀ σ : Gal(K'/ℚ),
            (X ^ p - C (σ α)).map (τ : K' →+* K') = X ^ p - C ((τ * σ) α) := by
          intro σ
          simp [AlgEquiv.mul_apply]
        simp_rw [h1]
        exact Fintype.prod_equiv (Equiv.mulLeft τ) _ _ (fun _ => rfl)
      have hcoeff := congrArg (fun P => P.coeff k) hτmap
      simpa [Polynomial.coeff_map] using hcoeff
    obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp ((IsGalois.mem_bot_iff_fixed _).mpr hfix)
    exact ⟨r, hr.symm⟩
  choose qcoeff hqcoeff using hQK_rat
  let Q : ℚ[X] := ∑ k ∈ Finset.range (QK.natDegree + 1), C (qcoeff k) * X ^ k
  have hQ_map : Q.map (algebraMap ℚ K') = QK := by
    ext k
    rw [Polynomial.coeff_map]
    dsimp [Q]
    rw [finsetSum_coeff]
    simp_rw [coeff_C_mul, coeff_X_pow]
    by_cases hk : k < QK.natDegree + 1
    · rw [Finset.sum_eq_single k]
      · simp [hqcoeff k]
      · intro b _ hbk; simp [hbk.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
    · rw [Finset.sum_eq_zero]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := QK) (by omega), map_zero]
      · intro b hb
        have hbk : b ≠ k := by have := Finset.mem_range.mp hb; omega
        simp [hbk.symm]
  have hQ_ne : Q ≠ 0 := by
    intro h0
    apply hQK_monic.ne_zero
    rw [← hQ_map, h0, Polynomial.map_zero]
  exact ⟨Q, hQ_ne, hQ_map⟩

/-- Build the Galois closure `L = (P * Q).SplittingField` over `ℚ` and verify that it satisfies
all hypotheses of `kummer_galois_descent`. -/
private lemma realize_from_K'_splitting
    (K' : Type) [Field K'] [NumberField K'] [IsGalois ℚ K']
    (P : ℚ[X]) (hP_ne : P ≠ 0) [IsSplittingField ℚ K' P]
    (K₀ : IntermediateField ℚ K') [Normal ℚ K₀]
    (p : ℕ) [Fact p.Prime] (ζ : K') (hζ : IsPrimitiveRoot ζ p)
    (ω : Gal(K'/ℚ) →* (ZMod p)ˣ)
    (hω_apply : ∀ σ : Gal(K'/ℚ), σ ζ = ζ ^ ((ω σ : ZMod p).val))
    (hω_inj_H : ∀ σ ∈ K₀.fixingSubgroup, ω σ = 1 → σ = 1) :
    ∃ (L₀ : Type) (_ : Field L₀) (_ : Algebra ℚ L₀) (_ : FiniteDimensional ℚ L₀)
      (_ : IsGalois ℚ L₀),
      Nonempty (Gal(L₀/ℚ) ≃* RegularWreathProduct (Multiplicative (ZMod p)) Gal(K₀/ℚ)) := by
  classical
  have hp : p.Prime := Fact.out
  obtain ⟨v₀, αO, hαO_ne, hαO_equiv, hv_diag, hv_off⟩ :=
    exists_kummer_element K' p K₀.fixingSubgroup ω
  let α : K' := (αO : K')
  have hα_ne : α ≠ 0 := NumberField.RingOfIntegers.coe_ne_zero_iff.mpr hαO_ne
  have hα_equiv : ∀ γ ∈ K₀.fixingSubgroup,
      ∃ β : K', β ≠ 0 ∧ α ^ ((ω γ : ZMod p).val) = γ α * β ^ p := by
    intro γ hγ
    obtain ⟨βO, hβO_ne, hβO_eq⟩ := hαO_equiv ⟨γ, hγ⟩
    refine ⟨(βO : K'), NumberField.RingOfIntegers.coe_ne_zero_iff.mpr hβO_ne, ?_⟩
    have h1 := congrArg (algebraMap (𝓞 K') K') hβO_eq
    simpa [α, autToRingOfIntegers_coe] using h1
  obtain ⟨Q, hQ_ne, hQ_map⟩ := exists_kummer_poly_rat K' p hp α
  have hPQ_ne : P * Q ≠ 0 := mul_ne_zero hP_ne hQ_ne
  -- Instantiate L = (P * Q).SplittingField directly (no `let L := ...`).
  have hL_issplit : IsSplittingField ℚ (P * Q).SplittingField (P * Q) := by
    convert Polynomial.IsSplittingField.splittingField (P * Q)
    exact algebra_rat_eq _ _
  let _ : IsSplittingField ℚ (P * Q).SplittingField (P * Q) := hL_issplit
  have hL_splits : ((P * Q).map (algebraMap ℚ (P * Q).SplittingField)).Splits :=
    Polynomial.IsSplittingField.splits (P * Q).SplittingField (P * Q)
  have hP_splits_L : (P.map (algebraMap ℚ (P * Q).SplittingField)).Splits :=
    hL_splits.of_dvd (Polynomial.map_ne_zero hPQ_ne) (Polynomial.map_dvd _ (dvd_mul_right P Q))
  have hQ_splits_L : (Q.map (algebraMap ℚ (P * Q).SplittingField)).Splits :=
    hL_splits.of_dvd (Polynomial.map_ne_zero hPQ_ne) (Polynomial.map_dvd _ (dvd_mul_left Q P))
  let _ : Normal ℚ (P * Q).SplittingField :=
    Normal.of_isSplittingField (P * Q)
  let _ : IsGalois ℚ (P * Q).SplittingField := ⟨⟩
  let ι : K' →ₐ[ℚ] (P * Q).SplittingField :=
    Polynomial.IsSplittingField.lift K' P hP_splits_L
  let proj : Gal(K'/ℚ) →* Gal(K₀/ℚ) := AlgEquiv.restrictNormalHom K₀
  choose s hs_sec using AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := K₀) K'
  have hQ_map_L : Q.map (algebraMap ℚ (P * Q).SplittingField) =
      ∏ σ : Gal(K'/ℚ), (X ^ p - C (ι (σ α))) := by
    have hcomp : (algebraMap ℚ (P * Q).SplittingField) = ι.toRingHom.comp (algebraMap ℚ K') := by
      ext q
      exact (ι.commutes q).symm
    rw [hcomp, ← Polynomial.map_map, hQ_map, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun σ _ => ?_
    simp
  have hx_ex : ∀ g : Gal(K₀/ℚ), ∃ y : (P * Q).SplittingField, y ^ p = ι (s g α) := by
    intro g
    have hdvd : (X ^ p - C (ι (s g α)) : (P * Q).SplittingField[X]) ∣
        Q.map (algebraMap ℚ (P * Q).SplittingField) := by
      rw [hQ_map_L]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_univ (s g))
    have hQ_L_ne : Q.map (algebraMap ℚ (P * Q).SplittingField) ≠ 0 :=
      Polynomial.map_ne_zero hQ_ne
    have hfac_splits : ((X ^ p - C (ι (s g α)) : (P * Q).SplittingField[X])).Splits :=
      hQ_splits_L.of_dvd hQ_L_ne hdvd
    have hdeg_pos : 0 < (X ^ p - C (ι (s g α)) : (P * Q).SplittingField[X]).natDegree := by
      rw [natDegree_X_pow_sub_C]
      exact hp.pos
    have hroots_ne : (X ^ p - C (ι (s g α)) : (P * Q).SplittingField[X]).roots ≠ 0 := by
      intro h0
      have hcard := hfac_splits.natDegree_eq_card_roots
      rw [h0, Multiset.card_zero] at hcard
      omega
    obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero hroots_ne
    have hroot : (X ^ p - C (ι (s g α))).IsRoot y :=
      (Polynomial.mem_roots (monic_X_pow_sub_C _ hp.ne_zero).ne_zero).mp hy
    rw [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hroot
    exact ⟨y, hroot⟩
  choose x hx_pow using hx_ex
  -- Verify L = adjoin ι.fieldRange (Set.range x).
  have hL_gen : IntermediateField.adjoin ι.fieldRange (Set.range x) = ⊤ := by
    let E : IntermediateField ℚ (P * Q).SplittingField :=
      IntermediateField.restrictScalars ℚ (IntermediateField.adjoin ι.fieldRange (Set.range x))
    have hι_mem : ∀ y : K', ι y ∈ E := fun y =>
      IntermediateField.algebraMap_mem (IntermediateField.adjoin ι.fieldRange (Set.range x))
        ⟨ι y, ⟨y, rfl⟩⟩
    have hx_mem : ∀ g : Gal(K₀/ℚ), x g ∈ E := fun g =>
      IntermediateField.subset_adjoin ι.fieldRange (Set.range x) ⟨g, rfl⟩
    have hroots_le : (P * Q).rootSet (P * Q).SplittingField ⊆ (E : Set (P * Q).SplittingField) := by
      intro r hr
      rw [Polynomial.mem_rootSet_of_ne hPQ_ne, map_mul, mul_eq_zero] at hr
      rcases hr with hrP | hrQ
      · -- Root of P lies in ι.fieldRange since P splits in K'.
        have hP_splits_K' : (P.map (algebraMap ℚ K')).Splits :=
          Polynomial.IsSplittingField.splits K' P
        have hroots_img : r ∈ (P.map (algebraMap ℚ (P * Q).SplittingField)).roots := by
          rw [Polynomial.mem_roots (Polynomial.map_ne_zero hP_ne), IsRoot.def,
            Polynomial.eval_map]
          exact hrP
        have hcomp : (algebraMap ℚ (P * Q).SplittingField) = ι.toRingHom.comp (algebraMap ℚ K') := by
          ext q; exact (ι.commutes q).symm
        rw [hcomp, ← Polynomial.map_map, hP_splits_K'.roots_map ι.toRingHom,
          Multiset.mem_map] at hroots_img
        obtain ⟨r0, _, rfl⟩ := hroots_img
        exact hι_mem r0
      · -- Root of Q satisfies r^p = ι(σ α) for some σ, hence lies in E.
        have hQev : (Q.map (algebraMap ℚ (P * Q).SplittingField)).eval r = 0 := by
          rw [Polynomial.eval_map]; exact hrQ
        rw [hQ_map_L, eval_prod] at hQev
        obtain ⟨σ, _, hσr⟩ := Finset.prod_eq_zero_iff.mp hQev
        rw [eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hσr
        let g : Gal(K₀/ℚ) := proj σ
        let γ : Gal(K'/ℚ) := (s g)⁻¹ * σ
        have hγH : γ ∈ K₀.fixingSubgroup := by
          rw [IntermediateField.mem_fixingSubgroup_iff]
          intro y hy
          have hcomm := AlgEquiv.restrictNormal_commutes γ K₀ ⟨y, hy⟩
          have hpg : proj γ = 1 := by
            dsimp [γ]
            rw [map_mul, map_inv, hs_sec, inv_mul_cancel]
          change ((proj γ ⟨y, hy⟩ : K₀) : K') = γ y at hcomm
          rw [hpg] at hcomm
          exact hcomm.symm
        obtain ⟨β, hβ_ne, hβα⟩ := hα_equiv γ hγH
        have hβL_ne : ι (s g β) ≠ 0 := by
          intro h0
          exact hβ_ne ((s g).injective (ι.injective (h0.trans (map_zero ι).symm) |>.trans
            (map_zero (s g)).symm))
        have hxg_ne : x g ≠ 0 := by
          intro h0
          have h1 : ι (s g α) = 0 := by rw [← hx_pow g, h0, zero_pow hp.ne_zero]
          exact hα_ne ((s g).injective (ι.injective (h1.trans (map_zero ι).symm) |>.trans
            (map_zero (s g)).symm))
        have hpow_eq : (r * ι (s g β)) ^ p = (x g ^ ((ω γ : ZMod p).val)) ^ p := by
          rw [mul_pow, hσr, ← map_pow, ← map_mul, ← pow_mul, mul_comm _ p, pow_mul, hx_pow g,
            ← map_pow]
          have h1 : σ α = s g (γ α) := by
            dsimp [γ]
            change σ α = (s g * ((s g)⁻¹ * σ)) α
            rw [mul_inv_cancel_left]
          rw [h1, ← map_mul, ← map_pow, ← hβα, map_pow]
        have hdiv1 : (r * ι (s g β) / x g ^ ((ω γ : ZMod p).val)) ^ p = 1 := by
          rw [div_pow, hpow_eq, div_self (pow_ne_zero p (pow_ne_zero _ hxg_ne))]
        have hζL : IsPrimitiveRoot (ι ζ) p := hζ.map_of_injective ι.injective
        obtain ⟨k, _, hk⟩ := hζL.eq_pow_of_pow_eq_one hdiv1
        have hr_eq : r = (ι ζ) ^ k * x g ^ ((ω γ : ZMod p).val) / ι (s g β) := by
          have h1 : r * ι (s g β) = (ι ζ) ^ k * x g ^ ((ω γ : ZMod p).val) := by
            rw [hk, div_mul_cancel₀ _ (pow_ne_zero _ hxg_ne)]
          exact eq_div_of_mul_eq hβL_ne h1
        rw [hr_eq]
        exact E.div_mem (E.mul_mem (pow_mem (hι_mem ζ) k) (pow_mem (hx_mem g) _))
          (hι_mem (s g β))
    have hE_top : E = ⊤ := by
      rw [eq_top_iff]
      intro y _
      have hy : y ∈ Algebra.adjoin ℚ ((P * Q).rootSet (P * Q).SplittingField) := by
        rw [Polynomial.IsSplittingField.adjoin_rootSet (P * Q).SplittingField (P * Q)]
        trivial
      have hsub : Algebra.adjoin ℚ ((P * Q).rootSet (P * Q).SplittingField) ≤ E.toSubalgebra := by
        rw [Algebra.adjoin_le_iff]
        exact hroots_le
      exact hsub hy
    rw [eq_top_iff]
    intro y _
    have hy : y ∈ E := hE_top ▸ IntermediateField.mem_top
    exact hy
  exact kummer_galois_descent K' (P * Q).SplittingField K₀ p ζ hζ ι α hα_ne ω hω_apply hω_inj_H
    s hs_sec hα_equiv (fun σ => (actSpectrum σ v₀).valuation K') hv_diag hv_off x hx_pow hL_gen

/-- General prime regular wreath product realization theorem over `ℚ` (no bound on `Nat.card D`). -/
protected lemma prime_wreath_realizable
    (D M : Type) [Group D] [Group M] [Finite D] [Finite M] (hp : (Nat.card D).Prime)
    (hK : ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K) (_ : FiniteDimensional ℚ K)
      (_ : IsGalois ℚ K) (π : Gal(K/ℚ) →* M), Function.Surjective π) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L) (_ : FiniteDimensional ℚ L)
      (_ : IsGalois ℚ L) (π : Gal(L/ℚ) →* RegularWreathProduct D M), Function.Surjective π := by
  classical
  let _ : Fact (Nat.card D).Prime := ⟨hp⟩
  obtain ⟨K, _, hAlgK, _, _, πM, hπM⟩ := hK
  have hcharK : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  have halgK_eq : hAlgK = DivisionRing.toRatAlgebra := algebra_rat_eq _ _
  subst halgK_eq
  obtain ⟨prim, hprim⟩ := Field.exists_primitive_element ℚ K
  have hmin_ne : minpoly ℚ prim ≠ 0 :=
    minpoly.ne_zero (Algebra.IsIntegral.isIntegral prim)
  have hcyc_ne : Polynomial.cyclotomic (Nat.card D) ℚ ≠ 0 :=
    Polynomial.cyclotomic_ne_zero (Nat.card D) ℚ
  let P : ℚ[X] := minpoly ℚ prim * Polynomial.cyclotomic (Nat.card D) ℚ
  have hP_ne : P ≠ 0 := mul_ne_zero hmin_ne hcyc_ne
  -- Instantiate K' = P.SplittingField directly (no `let K' := ...`).
  have hK'_issplit : IsSplittingField ℚ P.SplittingField P := by
    convert Polynomial.IsSplittingField.splittingField P
    exact algebra_rat_eq _ _
  let _ : IsSplittingField ℚ P.SplittingField P := hK'_issplit
  have hP_splits : (P.map (algebraMap ℚ P.SplittingField)).Splits :=
    Polynomial.IsSplittingField.splits P.SplittingField P
  have hmin_splits : ((minpoly ℚ prim).map (algebraMap ℚ P.SplittingField)).Splits :=
    hP_splits.of_dvd (Polynomial.map_ne_zero hP_ne) (Polynomial.map_dvd _ (dvd_mul_right _ _))
  have hcyc_splits :
      ((Polynomial.cyclotomic (Nat.card D) ℚ).map (algebraMap ℚ P.SplittingField)).Splits :=
    hP_splits.of_dvd (Polynomial.map_ne_zero hP_ne) (Polynomial.map_dvd _ (dvd_mul_left _ _))
  let _ : Normal ℚ P.SplittingField := Normal.of_isSplittingField P
  let _ : IsGalois ℚ P.SplittingField := ⟨⟩
  have hK'_char : CharZero P.SplittingField :=
    charZero_of_injective_algebraMap (algebraMap ℚ P.SplittingField).injective
  have hK'_fd : FiniteDimensional ℚ P.SplittingField :=
    Polynomial.IsSplittingField.finiteDimensional P.SplittingField P
  let _ : NumberField P.SplittingField := ⟨⟩
  -- Embed K →ₐ[ℚ] P.SplittingField using the primitive element power basis.
  have hprim_root : ∃ r : P.SplittingField, aeval r (minpoly ℚ prim) = 0 := by
    have hdeg_pos : 0 < (minpoly ℚ prim).natDegree :=
      minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral prim)
    have hroots_ne : ((minpoly ℚ prim).map (algebraMap ℚ P.SplittingField)).roots ≠ 0 := by
      intro h0
      have hcard := hmin_splits.natDegree_eq_card_roots
      rw [h0, Multiset.card_zero,
        Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ P.SplittingField).injective] at hcard
      omega
    obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero hroots_ne
    have hroot := (Polynomial.mem_roots (Polynomial.map_ne_zero hmin_ne)).mp hr
    rw [IsRoot.def, Polynomial.eval_map] at hroot
    exact ⟨r, hroot⟩
  obtain ⟨r_prim, hr_prim⟩ := hprim_root
  let pbK : PowerBasis ℚ K :=
    (IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral prim)).map
      ((IntermediateField.equivOfEq hprim).trans IntermediateField.topEquiv)
  have hpbK_gen : pbK.gen = prim := rfl
  have hpbK_eval : aeval r_prim (minpoly ℚ pbK.gen) = 0 := by
    rw [hpbK_gen]; exact hr_prim
  let ιK : K →ₐ[ℚ] P.SplittingField := pbK.lift r_prim hpbK_eval
  let K₀ : IntermediateField ℚ P.SplittingField := ιK.fieldRange
  let eK₀ : K ≃ₐ[ℚ] K₀ := algEquivFieldRange ιK
  have hK₀_norm : Normal ℚ K₀ := Normal.of_algEquiv eK₀
  -- Pick a primitive p-th root of unity ζ in P.SplittingField.
  have hζ_ex : ∃ ζ : P.SplittingField, IsPrimitiveRoot ζ (Nat.card D) := by
    have hdeg_pos : 0 < (Polynomial.cyclotomic (Nat.card D) ℚ).natDegree := by
      rw [Polynomial.natDegree_cyclotomic]
      exact Nat.totient_pos.mpr hp.pos
    have hroots_ne : ((Polynomial.cyclotomic (Nat.card D) ℚ).map
        (algebraMap ℚ P.SplittingField)).roots ≠ 0 := by
      intro h0
      have hcard := hcyc_splits.natDegree_eq_card_roots
      rw [h0, Multiset.card_zero,
        Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ P.SplittingField).injective] at hcard
      omega
    obtain ⟨ζ, hζr⟩ := Multiset.exists_mem_of_ne_zero hroots_ne
    have hroot := (Polynomial.mem_roots (Polynomial.map_ne_zero hcyc_ne)).mp hζr
    rw [Polynomial.map_cyclotomic] at hroot
    have hchar : CharZero P.SplittingField :=
      charZero_of_injective_algebraMap (algebraMap ℚ P.SplittingField).injective
    let _ : NeZero ((Nat.card D : ℕ) : P.SplittingField) := ⟨Nat.cast_ne_zero.mpr hp.ne_zero⟩
    exact ⟨ζ, (Polynomial.isRoot_cyclotomic_iff (n := Nat.card D)).mp hroot⟩
  obtain ⟨ζ, hζ⟩ := hζ_ex
  -- Cyclotomic character ω : Gal(P.SplittingField / ℚ) →* (ZMod p)ˣ.
  have hω_ex : ∀ σ : Gal(P.SplittingField/ℚ),
      ∃ u : (ZMod (Nat.card D))ˣ, σ ζ = ζ ^ (u : ZMod (Nat.card D)).val := by
    intro σ
    have hpow1 : (σ ζ) ^ Nat.card D = 1 := by
      rw [← map_pow, hζ.pow_eq_one, map_one]
    obtain ⟨k, hk_lt, hk_eq⟩ := hζ.eq_pow_of_pow_eq_one hpow1
    have hk_ne0 : k ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at hk_eq
      have hζ1 : ζ = 1 := σ.injective (hk_eq.symm.trans (map_one σ).symm)
      exact hp.ne_one (hζ.unique (hζ1 ▸ IsPrimitiveRoot.one))
    have hk_zmod_ne : (k : ZMod (Nat.card D)) ≠ 0 := by
      intro h0
      have hdvd : Nat.card D ∣ k := (ZMod.natCast_eq_zero_iff k (Nat.card D)).mp h0
      exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hk_ne0) hk_lt hdvd
    refine ⟨Units.mk0 (k : ZMod (Nat.card D)) hk_zmod_ne, ?_⟩
    simpa [ZMod.val_natCast_of_lt hk_lt] using hk_eq.symm
  choose ωfun hω_apply using hω_ex
  have hpow_zmod : ∀ (u₁ u₂ : (ZMod (Nat.card D))ˣ),
      ζ ^ (u₁ : ZMod (Nat.card D)).val = ζ ^ (u₂ : ZMod (Nat.card D)).val → u₁ = u₂ := by
    intro u₁ u₂ h
    apply Units.ext
    exact ZMod.val_injective _ (hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h)
  let ω : Gal(P.SplittingField/ℚ) →* (ZMod (Nat.card D))ˣ :=
    { toFun := ωfun
      map_one' := by
        apply hpow_zmod
        rw [← hω_apply 1, AlgEquiv.one_apply, Units.val_one, ZMod.val_one, pow_one]
      map_mul' := fun σ τ => by
        apply hpow_zmod
        rw [← hω_apply (σ * τ)]
        change σ (τ ζ) = ζ ^ ((ωfun σ * ωfun τ : (ZMod (Nat.card D))ˣ) : ZMod (Nat.card D)).val
        rw [hω_apply τ, map_pow, hω_apply σ, ← pow_mul, Units.val_mul, ZMod.val_mul]
        conv_lhs =>
          rw [← Nat.mod_add_div ((ωfun σ : ZMod (Nat.card D)).val *
            (ωfun τ : ZMod (Nat.card D)).val) (Nat.card D), pow_add, pow_mul, hζ.pow_eq_one,
            one_pow, mul_one] }
  have hω_inj_H : ∀ σ ∈ K₀.fixingSubgroup, ω σ = 1 → σ = 1 := by
    intro σ hσK hσω
    have hσζ : σ ζ = ζ := by
      have h1 := hω_apply σ
      change σ ζ = ζ ^ ((ω σ : (ZMod (Nat.card D))ˣ) : ZMod (Nat.card D)).val at h1
      rw [hσω, Units.val_one, ZMod.val_one, pow_one] at h1
      exact h1
    let Fix : Subalgebra ℚ P.SplittingField :=
      { carrier := {y : P.SplittingField | σ y = y}
        mul_mem' := fun hx hy => by change σ (_ * _) = _; rw [map_mul, hx, hy]
        one_mem' := map_one σ
        add_mem' := fun hx hy => by change σ (_ + _) = _; rw [map_add, hx, hy]
        zero_mem' := map_zero σ
        algebraMap_mem' := fun q => σ.commutes q }
    have hsub : Algebra.adjoin ℚ (P.rootSet P.SplittingField) ≤ Fix := by
      rw [Algebra.adjoin_le_iff]
      intro r hr
      rw [Polynomial.mem_rootSet_of_ne hP_ne, map_mul, mul_eq_zero] at hr
      rcases hr with hrMin | hrCyc
      · -- Root of minpoly ℚ prim lies in K₀ since K₀ / ℚ is normal and ιK prim ∈ K₀.
        have hmin_splits_K₀ : ((minpoly ℚ prim).map (algebraMap ℚ K₀)).Splits := by
          have hprim_K₀ : minpoly ℚ (eK₀ prim) = minpoly ℚ prim :=
            minpoly.algHom_eq eK₀.toAlgHom eK₀.injective prim
          rw [← hprim_K₀]
          exact Normal.splits hK₀_norm (eK₀ prim)
        have hrmem : r ∈ ((minpoly ℚ prim).map (algebraMap ℚ P.SplittingField)).roots := by
          rw [Polynomial.mem_roots (Polynomial.map_ne_zero hmin_ne), IsRoot.def,
            Polynomial.eval_map]
          exact hrMin
        have hcomp : algebraMap ℚ P.SplittingField = K₀.val.toRingHom.comp (algebraMap ℚ K₀) :=
          RingHom.ext_rat _ _
        rw [hcomp, ← Polynomial.map_map, hmin_splits_K₀.roots_map K₀.val.toRingHom,
          Multiset.mem_map] at hrmem
        obtain ⟨r0, _, rfl⟩ := hrmem
        exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσK r0.1 r0.2
      · -- Root of cyclotomic (Nat.card D) is a power of ζ, hence fixed by σ.
        have hroot : (Polynomial.cyclotomic (Nat.card D) P.SplittingField).IsRoot r := by
          rw [IsRoot.def, ← Polynomial.map_cyclotomic (Nat.card D) (algebraMap ℚ P.SplittingField),
            Polynomial.eval_map]
          exact hrCyc
        let _ : NeZero ((Nat.card D : ℕ) : P.SplittingField) := ⟨Nat.cast_ne_zero.mpr hp.ne_zero⟩
        have hr_prim : IsPrimitiveRoot r (Nat.card D) :=
          (Polynomial.isRoot_cyclotomic_iff (n := Nat.card D)).mp hroot
        obtain ⟨k, _, hk⟩ := hζ.eq_pow_of_pow_eq_one hr_prim.pow_eq_one
        change σ r = r
        rw [← hk, map_pow, hσζ]
    rw [Polynomial.IsSplittingField.adjoin_rootSet P.SplittingField P, top_le_iff] at hsub
    ext y
    have hy : y ∈ Fix := hsub ▸ Algebra.mem_top
    exact hy
  -- Apply realize_from_K'_splitting to get L₀ with Gal(L₀/ℚ) ≃* Multiplicative (ZMod p) ≀ᵣ Gal(K₀/ℚ).
  obtain ⟨L₀, _, _, _, _, ⟨eL₀⟩⟩ :=
    realize_from_K'_splitting P.SplittingField P hP_ne K₀ (Nat.card D) ζ hζ ω hω_apply hω_inj_H
  -- Compose with D ≃* Multiplicative (ZMod p) and Gal(K₀/ℚ) ≃* Gal(K/ℚ) ↠ M.
  let eD : Multiplicative (ZMod (Nat.card D)) ≃* D := mulEquivMultiplicativeZMod D hp
  let πK₀ : Gal(K₀/ℚ) →* M := πM.comp (AlgEquiv.autCongr eK₀.symm).toMonoidHom
  have hπK₀ : Function.Surjective πK₀ := hπM.comp (AlgEquiv.autCongr eK₀.symm).surjective
  obtain ⟨φR, hφR⟩ := wreathSurjRight (D := Multiplicative (ZMod (Nat.card D))) πK₀ hπK₀
  let φ : Gal(L₀/ℚ) →* RegularWreathProduct D M :=
    (wreathMapLeft eD).toMonoidHom.comp (φR.comp eL₀.toMonoidHom)
  have hφ : Function.Surjective φ :=
    (wreathMapLeft eD).surjective.comp (hφR.comp eL₀.surjective)
  exact ⟨L₀, inferInstance, inferInstance, inferInstance, inferInstance, φ, hφ⟩

end GaloisDescentAndMainTheorem

end OMA

/-- Realization of prime regular wreath products `D ≀ᵣ M` over `ℚ` (`Nat.card D ≤ 100`). -/
theorem OMA.solution : OMA.R_InverseGalois_inverse_galois_problem_R1_H2_R1_H2_R3_H1_R1.H1 := by
  intro D M _ _ _ _ _ hp hK
  exact OMA.prime_wreath_realizable D M hp hK
