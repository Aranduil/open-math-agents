import OMAStatements.S_mo_200721
import Mathlib
-- Credit: @pankajarm

namespace OMA.X111w8c

open OMA.S_mo_200721

abbrev toMS (S : OMA.S_mo_200721.Semigroup) : _root_.Semigroup S.Carrier :=
  { mul := S.mul, mul_assoc := S.mul_assoc }

theorem p1a (S : OMA.S_mo_200721.Semigroup) (a b c : S.Carrier) :
    IsGroupInv S a b → IsGroupInv S a c → b = c := by
  let _ := toMS S
  have e : ∀ x y : S.Carrier, S.mul x y = x * y := fun _ _ => rfl
  rintro ⟨h1, h2, h3⟩ ⟨k1, k2, k3⟩
  simp only [e] at *
  have hfa : (a * c) * a = a := k1
  have haf : a * (c * a) = a := by rw [← mul_assoc]; exact k1
  have he1 : a * b = (a * c) * (a * b) := by rw [← mul_assoc, hfa]
  have he2 : b * a = (b * a) * (c * a) := by rw [mul_assoc b a, haf]
  have hf1 : a * c = (a * b) * (a * c) := by rw [← mul_assoc, h1]
  have hf2 : c * a = (c * a) * (b * a) := by rw [mul_assoc c a, ← mul_assoc a b a, h1]
  have hef : a * b = a * c := by
    calc a * b = (a * c) * (a * b) := he1
      _ = (c * a) * (b * a) := by rw [h3, k3]
      _ = c * a := hf2.symm
      _ = a * c := k3.symm
  calc b = (b * a) * b := h2.symm
    _ = b * (a * b) := mul_assoc _ _ _
    _ = b * (a * c) := by rw [hef]
    _ = (b * a) * c := (mul_assoc _ _ _).symm
    _ = (a * b) * c := by rw [h3]
    _ = (a * c) * c := by rw [hef]
    _ = (c * a) * c := by rw [k3]
    _ = c := k2

theorem p1b (S : OMA.S_mo_200721.Semigroup) (a : S.Carrier) :
    IsGroupElem S a → IsSquareCancellable S a := by
  let _ := toMS S
  have e : ∀ x y : S.Carrier, S.mul x y = x * y := fun _ _ => rfl
  rintro ⟨b, h1, h2, h3⟩
  simp only [IsSquareCancellable, e] at *
  have L : ∀ x, a * x = b * ((a * a) * x) := by
    intro x
    calc a * x = ((a * b) * a) * x := by rw [h1]
      _ = b * ((a * a) * x) := by rw [h3]; simp only [mul_assoc]
  have R : ∀ x, x * a = (x * (a * a)) * b := by
    intro x
    calc x * a = x * ((a * b) * a) := by rw [h1]
      _ = x * (a * (b * a)) := by rw [mul_assoc a b a]
      _ = x * (a * (a * b)) := by rw [h3]
      _ = (x * (a * a)) * b := by simp only [mul_assoc]
  refine ⟨fun x y h => ?_, fun x y h => ?_, fun x h => ?_, fun x h => ?_⟩
  · rw [L x, L y, h]
  · rw [R x, R y, h]
  · rw [L x, h]
    calc b * (a * a) = (b * a) * a := (mul_assoc _ _ _).symm
      _ = a := by rw [← h3, h1]
  · rw [R x, h]
    calc (a * a) * b = a * (a * b) := mul_assoc _ _ _
      _ = a := by rw [h3, ← mul_assoc, h1]

abbrev toMG (G : OMA.S_mo_200721.Group) : _root_.Group G.Carrier :=
  { mul := G.mul, one := G.one, inv := G.inv, mul_assoc := G.mul_assoc, one_mul := G.one_mul,
    mul_one := G.mul_one, inv_mul_cancel := G.inv_mul }

section rees
variable {T : OMA.S_mo_200721.Semigroup} {I Λ : Type} {P : Λ → I → Option T.Carrier}

lemma rm_ss {i j : I} {l m : Λ} {g h p : T.Carrier} (hp : P l j = some p) :
    reesMul T P (some (i, g, l)) (some (j, h, m)) = some (i, T.mul (T.mul g p) h, m) := by
  simp [reesMul, hp]

lemma rm_sn {i j : I} {l m : Λ} {g h : T.Carrier} (hp : P l j = none) :
    reesMul T P (some (i, g, l)) (some (j, h, m)) = none := by
  simp [reesMul, hp]

lemma rm_nl (x) : reesMul T P none x = none := rfl
lemma rm_nr (x) : reesMul T P x none = none := by cases x <;> rfl

lemma sx {α : Type} {a : I} {b : Λ} {x y : α} (h : x = y) :
    (some (a, x, b) : Option (I × α × Λ)) = some (a, y, b) := by rw [h]

lemma rq (x y) : (reesMatrixSemigroup T I Λ P).mul x y = reesMul T P x y := rfl
lemma rq' (x y) : (reesMatrixSemigroup T I Λ P).toSemigroup.mul x y = reesMul T P x y := rfl
lemma rz : (reesMatrixSemigroup T I Λ P).zero = none := rfl

end rees

theorem p1c (G : OMA.S_mo_200721.Group) (I Λ : Type) (i0 : I) (l0 : Λ)
    (P : Λ → I → Option G.Carrier) (hP : IsRegularMatrix P) :
    let Q := reesMatrixSemigroup G.toSemigroup I Λ P
    IsRegular Q.toSemigroup ∧
    IsZeroSimple Q ∧
    HasPrimitiveIdempotents Q ∧
    (∀ (i : I) (g : G.Carrier) (l : Λ),
      IsGroupElem Q.toSemigroup (some (i, g, l)) ↔ ∃ p : G.Carrier, P l i = some p) ∧
    (∀ (i : I) (g p : G.Carrier) (l : Λ),
      P l i = some p →
      IsGroupInv Q.toSemigroup (some (i, g, l))
        (some (i, G.mul (G.mul (G.inv p) (G.inv g)) (G.inv p), l))) := by
  intro Q
  let _ := toMG G
  have e : ∀ x y : G.Carrier, G.mul x y = x * y := fun _ _ => rfl
  have e' : ∀ x y : G.Carrier, G.toSemigroup.mul x y = x * y := fun _ _ => rfl
  have ei : ∀ x : G.Carrier, G.inv x = x⁻¹ := fun _ => rfl
  obtain ⟨hrow, hcol⟩ := hP
  have hinv : ∀ (i : I) (g p : G.Carrier) (l : Λ),
      P l i = some p →
      IsGroupInv Q.toSemigroup (some (i, g, l))
        (some (i, G.mul (G.mul (G.inv p) (G.inv g)) (G.inv p), l)) := by
    intro i g p l hp
    dsimp only [IsGroupInv, Q, reesMatrixSemigroup]
    simp only [rm_ss hp, e, e', ei]
    refine ⟨?_, ?_, ?_⟩ <;> (apply sx; group)
  refine ⟨?_, ?_, ?_, ?_, hinv⟩
  · rintro (_ | ⟨i, g, l⟩)
    · exact ⟨none, rfl⟩
    · obtain ⟨j, p, hp⟩ := hrow l
      obtain ⟨m, p', hp'⟩ := hcol i
      refine ⟨some (j, p⁻¹ * g⁻¹ * p'⁻¹, m), ?_⟩
      dsimp only [Q, reesMatrixSemigroup]
      rw [rm_ss hp, rm_ss hp']
      simp only [e']
      apply sx; group
  · refine ⟨?_, ?_⟩
    · obtain ⟨j, p, hp⟩ := hrow l0
      refine ⟨some (i0, 1, l0), some (j, 1, l0), ?_⟩
      dsimp only [Q, reesMatrixSemigroup]
      rw [rm_ss hp]; simp
    · rintro (_ | ⟨i, g, l⟩) b hb
      · exact absurd rfl hb
      rcases b with _ | ⟨j, h, m⟩
      · exact ⟨none, none, rfl⟩
      obtain ⟨k, p', hp'⟩ := hrow l
      obtain ⟨n, p, hp⟩ := hcol i
      refine ⟨some (j, h * (p * g * p')⁻¹, n), some (k, 1, m), ?_⟩
      dsimp only [Q, reesMatrixSemigroup]
      rw [rm_ss hp, rm_ss hp']
      simp only [e']
      apply sx; group
  · rintro (_ | ⟨i, g, l⟩) (_ | ⟨j, h, m⟩) he hf hee hff hef hfe
    · exact absurd rfl he
    · exact absurd rfl he
    · exact absurd rfl hf
    dsimp only [Q, reesMatrixSemigroup] at hee hff hef hfe
    cases hlj : P l j with
    | none => rw [rm_sn hlj] at hef; exact absurd hef.symm (by simp)
    | some p =>
      rw [rm_ss hlj] at hef
      simp only [Option.some.injEq, Prod.mk.injEq] at hef
      obtain ⟨-, -, rfl⟩ := hef
      cases hmi : P m i with
      | none => rw [rm_sn hmi] at hfe; exact absurd hfe.symm (by simp)
      | some p2 =>
        rw [rm_ss hmi] at hfe
        simp only [Option.some.injEq, Prod.mk.injEq] at hfe
        obtain ⟨rfl, -, -⟩ := hfe
        rw [hlj] at hmi
        cases hmi
        rw [rm_ss hlj] at hee hff
        simp only [Option.some.injEq, Prod.mk.injEq, e'] at hee hff
        have hg : g = p⁻¹ := by
          have := hee.2.1
          calc g = (g * p * g) * g⁻¹ * p⁻¹ := by group
            _ = p⁻¹ := by rw [this]; group
        have hh : h = p⁻¹ := by
          have := hff.2.1
          calc h = (h * p * h) * h⁻¹ * p⁻¹ := by group
            _ = p⁻¹ := by rw [this]; group
        rw [hg, hh]
  · intro i g l
    constructor
    · rintro ⟨b, h1, h2, h3⟩
      rcases b with _ | ⟨j, h, m⟩
      · dsimp only [Q, reesMatrixSemigroup] at h1
        rw [rm_nr, rm_nl] at h1; exact absurd h1 (by simp)
      dsimp only [Q, reesMatrixSemigroup] at h1 h3
      cases hlj : P l j with
      | none => rw [rm_sn hlj, rm_nl] at h1; exact absurd h1 (by simp)
      | some p =>
        rw [rm_ss hlj] at h3
        cases hmi : P m i with
        | none => rw [rm_sn hmi] at h3; exact absurd h3 (by simp)
        | some p2 =>
          rw [rm_ss hmi] at h3
          simp only [Option.some.injEq, Prod.mk.injEq] at h3
          obtain ⟨rfl, -, -⟩ := h3
          exact ⟨p, hlj⟩
    · rintro ⟨p, hp⟩
      exact ⟨_, hinv i g p l hp⟩

abbrev S3 : Semigroup0 where
  Carrier := Fin 3
  mul := fun a b => min a b
  mul_assoc := fun a b c => min_assoc a b c
  zero := 0
  zero_mul := fun a => by simp
  mul_zero := fun a => by simp

theorem p4c : ∃ S : Semigroup0,
      IsFiniteOfSize S 3 ∧
      (∀ x y : S.Carrier, S.mul x y = S.mul y x) ∧
      IsRegular S.toSemigroup ∧
      IsZeroPrime S ∧
      (∀ (G : OMA.S_mo_200721.Group) (I Λ : Type) (P : Λ → I → Option G.Carrier)
         (ι : Semigroup0Hom S (reesMatrixSemigroup G.toSemigroup I Λ P)),
        IsRegularMatrix P →
        ¬ (∀ x y : S.Carrier, ι.toFun x = ι.toFun y → x = y)) := by
  refine ⟨S3, ⟨Equiv.refl _⟩, fun x y => min_comm x y, fun (a : Fin 3) => ⟨a, show min (min a a) a = a by simp⟩, ?_, ?_⟩
  · show ∀ x y : Fin 3, x ≠ 0 → y ≠ 0 → ∃ s : Fin 3, min (min x s) y ≠ 0
    decide
  · intro G I Λ P ι hP hinj
    have h1 : ι.toFun (1 : Fin 3) ≠ none := by
      intro h
      have h0 : ι.toFun (0 : Fin 3) = none := ι.map_zero
      exact absurd (hinj _ _ (h.trans h0.symm)) (by decide)
    obtain ⟨⟨i, g, l⟩, hsome⟩ := Option.ne_none_iff_exists'.mp h1
    have hprim := (p1c G I Λ i l P hP).2.2.1
    have hm : ∀ a b : Fin 3, ι.toFun (min a b) =
        (reesMatrixSemigroup G.toSemigroup I Λ P).mul (ι.toFun a) (ι.toFun b) :=
      fun a b => ι.map_mul a b
    have hz : ∀ a : Fin 3, a ≠ 0 → ι.toFun a ≠ (reesMatrixSemigroup G.toSemigroup I Λ P).zero := by
      intro a ha h
      have h0 : ι.toFun (0 : Fin 3) = (reesMatrixSemigroup G.toSemigroup I Λ P).zero := ι.map_zero
      exact ha (hinj _ _ (h.trans h0.symm))
    have := hprim (ι.toFun 1) (ι.toFun 2) (hz 1 (by decide)) (hz 2 (by decide))
      (by rw [← hm]; rfl) (by rw [← hm]; rfl) (by rw [← hm]; rfl) (by rw [← hm]; rfl)
    exact absurd (hinj _ _ this) (by decide)

end OMA.X111w8c


namespace OMA.X114w4

open OMA.S_mo_200721 OreLocalization OMA.X111w8c

def Car (S : OMA.S_mo_200721.Semigroup) : Type := S.Carrier

instance carSG (S : OMA.S_mo_200721.Semigroup) : _root_.Semigroup (Car S) :=
  { mul := S.mul, mul_assoc := S.mul_assoc }

abbrev W (S : OMA.S_mo_200721.Semigroup) := WithOne (Car S)

def cw {S : OMA.S_mo_200721.Semigroup} (a : S.Carrier) : W S := WithOne.coe (α := Car S) a

lemma cmul (S : OMA.S_mo_200721.Semigroup) (a b : S.Carrier) :
    cw a * cw b = (cw (S.mul a b) : W S) := (WithOne.coe_mul (α := Car S) a b).symm

lemma cw_inj {S : OMA.S_mo_200721.Semigroup} {a b : S.Carrier} (h : (cw a : W S) = cw b) : a = b :=
  WithOne.coe_injective h

lemma wcases {S : OMA.S_mo_200721.Semigroup} (w : W S) : w = 1 ∨ ∃ a : S.Carrier, w = cw a := by
  cases w with
  | none => exact Or.inl rfl
  | some a => exact Or.inr ⟨a, rfl⟩

lemma ore_ex (S : OMA.S_mo_200721.Semigroup) (ho : IsLeftOre S) :
    ∀ r s : W S, ∃ p : W S × W S, p.1 * r = p.2 * s := by
  intro r s
  rcases wcases r with rfl | ⟨a, rfl⟩
  · exact ⟨(s, 1), by simp⟩
  rcases wcases s with rfl | ⟨b, rfl⟩
  · exact ⟨(1, cw a), by simp⟩
  obtain ⟨u, v, h⟩ := ho a b
  exact ⟨(cw u, cw v), by simp only [cmul]; rw [h]⟩

lemma cancel_ex (S : OMA.S_mo_200721.Semigroup) (hc : IsCancellative S) :
    ∀ (r₁ r₂ s : W S), r₁ * s = r₂ * s → ∃ s' : W S, s' * r₁ = s' * r₂ := by
  intro r₁ r₂ s h
  rcases wcases s with rfl | ⟨c, rfl⟩
  · exact ⟨1, by simpa using h⟩
  have key : ∀ b : S.Carrier, (cw c : W S) = cw b * cw c → S.mul b b = b := by
    intro b hb
    rw [cmul] at hb
    have hb' : c = S.mul b c := cw_inj hb
    apply hc.2 c
    refine (S.mul_assoc b b c).trans ?_
    rw [← hb', ← hb']
  rcases wcases r₁ with rfl | ⟨a, rfl⟩
  · rcases wcases r₂ with rfl | ⟨b, rfl⟩
    · exact ⟨1, rfl⟩
    · refine ⟨cw b, ?_⟩
      rw [one_mul] at h
      rw [mul_one, cmul, key b h]
  · rcases wcases r₂ with rfl | ⟨b, rfl⟩
    · refine ⟨cw a, ?_⟩
      rw [one_mul] at h
      rw [mul_one, cmul, key a h.symm]
    · refine ⟨1, ?_⟩
      rw [cmul, cmul] at h
      have := hc.2 c a b (cw_inj h)
      rw [this]

noncomputable def oreSetOf (S : OMA.S_mo_200721.Semigroup) (hc : IsCancellative S) (ho : IsLeftOre S) :
    OreSet (⊤ : Submonoid (W S)) where
  ore_right_cancel r₁ r₂ s h := by
    obtain ⟨s', hs'⟩ := cancel_ex S hc r₁ r₂ s h
    exact ⟨⟨s', Submonoid.mem_top _⟩, hs'⟩
  oreNum r s := (Classical.choose (ore_ex S ho r s)).2
  oreDenom r s := ⟨(Classical.choose (ore_ex S ho r s)).1, Submonoid.mem_top _⟩
  ore_eq r s := Classical.choose_spec (ore_ex S ho r s)

theorem p2 (S : OMA.S_mo_200721.Semigroup) (x0 : S.Carrier) (hc : IsCancellative S) (ho : IsLeftOre S) :
      ∃ (G : OMA.S_mo_200721.Group) (ι : SemigroupHom S G.toSemigroup),
        (∀ x y : S.Carrier, ι.toFun x = ι.toFun y → x = y) ∧
        (∀ g : G.Carrier, ∃ a b : S.Carrier, g = G.mul (G.inv (ι.toFun a)) (ι.toFun b)) := by
  let _ := oreSetOf S hc ho
  have hinv : ∀ x : OreLocalization (⊤ : Submonoid (W S)) (W S), ∃ y, y * x = 1 ∧ x * y = 1 := by
    intro x
    induction x using OreLocalization.ind with
    | c r s =>
      refine ⟨((s : W S) /ₒ (⟨r, Submonoid.mem_top _⟩ : (⊤ : Submonoid (W S)))), ?_, ?_⟩
      · exact OreLocalization.mul_inv s ⟨r, Submonoid.mem_top _⟩
      · exact OreLocalization.mul_inv ⟨r, Submonoid.mem_top _⟩ s
  let inv : OreLocalization (⊤ : Submonoid (W S)) (W S) → OreLocalization (⊤ : Submonoid (W S)) (W S) :=
    fun x => Classical.choose (hinv x)
  have inv_spec : ∀ x, inv x * x = 1 ∧ x * inv x = 1 := fun x => Classical.choose_spec (hinv x)
  have inv_uniq : ∀ x z, z * x = 1 → inv x = z := by
    intro x z hz
    calc inv x = (z * x) * inv x := by rw [hz, one_mul]
      _ = z := by rw [mul_assoc, (inv_spec x).2, mul_one]
  let G : OMA.S_mo_200721.Group :=
    { Carrier := OreLocalization (⊤ : Submonoid (W S)) (W S)
      mul := fun a b => a * b
      mul_assoc := fun a b c => mul_assoc a b c
      one := 1
      inv := inv
      one_mul := fun a => one_mul a
      mul_one := fun a => mul_one a
      inv_mul := fun a => (inv_spec a).1
      mul_inv := fun a => (inv_spec a).2 }
  let ι : SemigroupHom S G.toSemigroup :=
    { toFun := fun a => ((cw a : W S) /ₒ (1 : (⊤ : Submonoid (W S))))
      map_mul := fun a b => by
        show _ = ((cw a : W S) /ₒ (1 : (⊤ : Submonoid (W S)))) * _
        rw [OreLocalization.mul_div_one, cmul] }
  have hι : ∀ a, ι.toFun a = ((cw a : W S) /ₒ (1 : (⊤ : Submonoid (W S)))) := fun _ => rfl
  have hGm : ∀ a b : G.Carrier, G.mul a b = (a * b : OreLocalization (⊤ : Submonoid (W S)) (W S)) :=
    fun _ _ => rfl
  refine ⟨G, ι, ?_, ?_⟩
  · intro x y h
    rw [hι, hι, OreLocalization.oreDiv_eq_iff] at h
    obtain ⟨u, v, h1, h2⟩ := h
    simp only [Submonoid.coe_one, mul_one, smul_eq_mul, Submonoid.smul_def] at h1 h2
    rw [← h2] at h1
    obtain ⟨u, hu⟩ := u
    simp only at h1
    rcases wcases u with rfl | ⟨c, rfl⟩
    · simp only [one_mul] at h1; exact (cw_inj h1).symm
    · rw [cmul, cmul] at h1
      exact (hc.1 c y x (cw_inj h1)).symm
  · intro g
    have hcoe : ∀ w : W S, ∃ c : S.Carrier, (cw x0 : W S) * w = cw c := by
      intro w
      rcases wcases w with rfl | ⟨c, rfl⟩
      · exact ⟨x0, mul_one _⟩
      · exact ⟨S.mul x0 c, cmul S x0 c⟩
    induction g using OreLocalization.ind with
    | c r s =>
      obtain ⟨s, hs⟩ := s
      obtain ⟨b, hb⟩ := hcoe r
      obtain ⟨a, ha⟩ := hcoe s
      refine ⟨a, b, ?_⟩
      have e1 : r /ₒ (⟨s, hs⟩ : (⊤ : Submonoid (W S))) =
          (cw b : W S) /ₒ (⟨cw a, Submonoid.mem_top _⟩ : (⊤ : Submonoid (W S))) := by
        rw [OreLocalization.expand r ⟨s, hs⟩ (cw x0 : W S) (Submonoid.mem_top _)]
        simp only [smul_eq_mul, hb]
        congr 1
        exact Subtype.ext ha
      rw [e1]
      have e2 : G.inv (ι.toFun a) = 1 /ₒ (⟨cw a, Submonoid.mem_top _⟩ : (⊤ : Submonoid (W S))) := by
        apply inv_uniq
        rw [hι, OreLocalization.one_div_mul, one_mul]
        exact OreLocalization.div_eq_one' (Submonoid.mem_top _)
      rw [e2, hGm, hι, OreLocalization.one_div_mul, one_mul]


section R2
variable {T : OMA.S_mo_200721.Semigroup} {I Λ : Type} {P : Λ → I → Option T.Carrier}

lemma qm_ss {i j : I} {l m : Λ} {g h p : T.Carrier} (hp : P l j = some p) :
    (reesMatrixSemigroup T I Λ P).mul (some (i, g, l)) (some (j, h, m)) =
      some (i, T.mul (T.mul g p) h, m) := rm_ss hp

lemma qm_sn {i j : I} {l m : Λ} {g h : T.Carrier} (hp : P l j = none) :
    (reesMatrixSemigroup T I Λ P).mul (some (i, g, l)) (some (j, h, m)) = none := rm_sn hp

lemma ra (a b c : Option (I × T.Carrier × Λ)) :
    reesMul T P (reesMul T P a b) c = reesMul T P a (reesMul T P b c) :=
  (reesMatrixSemigroup T I Λ P).mul_assoc a b c

lemma row_of (i : I) (s : T.Carrier) (l : Λ) (x : Option (I × T.Carrier × Λ)) :
    reesMul T P (some (i, s, l)) x = none ∨
      ∃ w m, reesMul T P (some (i, s, l)) x = some (i, w, m) := by
  rcases x with _ | ⟨j, u, m⟩
  · exact Or.inl (rm_nr _)
  · cases h : P l j with
    | none => exact Or.inl (rm_sn h)
    | some p' => exact Or.inr ⟨_, m, rm_ss h⟩

lemma col_of (i : I) (s : T.Carrier) (l : Λ) (x : Option (I × T.Carrier × Λ)) :
    reesMul T P x (some (i, s, l)) = none ∨
      ∃ j w, reesMul T P x (some (i, s, l)) = some (j, w, l) := by
  rcases x with _ | ⟨j, u, m⟩
  · exact Or.inl rfl
  · cases h : P m i with
    | none => exact Or.inl (rm_sn h)
    | some p' => exact Or.inr ⟨j, _, rm_ss h⟩

lemma inj_left (hc : IsCancellative T) {i : I} {s p : T.Carrier} {l : Λ} (hp : P l i = some p)
    (z1 z2 : Option (I × T.Carrier × Λ))
    (h1 : z1 = none ∨ ∃ w m, z1 = some (i, w, m)) (h2 : z2 = none ∨ ∃ w m, z2 = some (i, w, m))
    (h : reesMul T P (some (i, s, l)) z1 = reesMul T P (some (i, s, l)) z2) : z1 = z2 := by
  rcases h1 with rfl | ⟨w, m, rfl⟩ <;> rcases h2 with rfl | ⟨w', m', rfl⟩
  · rfl
  · rw [rm_nr, rm_ss hp] at h; exact absurd h (by simp)
  · rw [rm_nr, rm_ss hp] at h; exact absurd h (by simp)
  · rw [rm_ss hp, rm_ss hp] at h
    simp only [Option.some.injEq, Prod.mk.injEq, true_and] at h
    rw [hc.1 _ _ _ h.1, h.2]

lemma inj_right (hc : IsCancellative T) {i : I} {s p : T.Carrier} {l : Λ} (hp : P l i = some p)
    (z1 z2 : Option (I × T.Carrier × Λ))
    (h1 : z1 = none ∨ ∃ j w, z1 = some (j, w, l)) (h2 : z2 = none ∨ ∃ j w, z2 = some (j, w, l))
    (h : reesMul T P z1 (some (i, s, l)) = reesMul T P z2 (some (i, s, l))) : z1 = z2 := by
  rcases h1 with rfl | ⟨j, w, rfl⟩ <;> rcases h2 with rfl | ⟨j', w', rfl⟩
  · rfl
  · rw [rm_nl, rm_ss hp] at h; exact absurd h (by simp)
  · rw [rm_nl, rm_ss hp] at h; exact absurd h (by simp)
  · rw [rm_ss hp, rm_ss hp] at h
    simp only [Option.some.injEq, Prod.mk.injEq, and_true] at h
    rw [h.1, hc.2 _ _ _ (hc.2 _ _ _ h.2)]

lemma sqc_iff (a : Option (I × T.Carrier × Λ)) :
    IsSquareCancellable (reesMatrixSemigroup T I Λ P).toSemigroup a ↔
    ((∀ x y, reesMul T P (reesMul T P a a) x = reesMul T P (reesMul T P a a) y →
        reesMul T P a x = reesMul T P a y) ∧
     (∀ x y, reesMul T P x (reesMul T P a a) = reesMul T P y (reesMul T P a a) →
        reesMul T P x a = reesMul T P y a) ∧
     (∀ x, reesMul T P (reesMul T P a a) x = reesMul T P a a → reesMul T P a x = a) ∧
     (∀ x, reesMul T P x (reesMul T P a a) = reesMul T P a a → reesMul T P x a = a)) := Iff.rfl

lemma sqc_of (hc : IsCancellative T) {i : I} {s p : T.Carrier} {l : Λ} (hp : P l i = some p) :
    IsSquareCancellable (reesMatrixSemigroup T I Λ P).toSemigroup (some (i, s, l)) := by
  have hr : ∀ x, reesMul T P (some (i, s, l)) x = none ∨
      ∃ w m, reesMul T P (some (i, s, l)) x = some (i, w, m) := row_of i s l
  have hcl : ∀ x, reesMul T P x (some (i, s, l)) = none ∨
      ∃ j w, reesMul T P x (some (i, s, l)) = some (j, w, l) := col_of i s l
  rw [sqc_iff]
  refine ⟨fun x y h => ?_, fun x y h => ?_, fun x h => ?_, fun x h => ?_⟩
  · rw [ra, ra] at h; exact inj_left hc hp _ _ (hr x) (hr y) h
  · rw [← ra, ← ra] at h; exact inj_right hc hp _ _ (hcl x) (hcl y) h
  · rw [ra] at h; exact inj_left hc hp _ _ (hr x) (Or.inr ⟨s, l, rfl⟩) h
  · rw [← ra] at h; exact inj_right hc hp _ _ (hcl x) (Or.inr ⟨i, s, rfl⟩) h

lemma not_sqc {i : I} {s : T.Carrier} {l : Λ} (hn : P l i = none) :
    ¬ IsSquareCancellable (reesMatrixSemigroup T I Λ P).toSemigroup (some (i, s, l)) := by
  intro h
  rw [sqc_iff] at h
  have := h.2.2.1 none (by rw [rm_sn hn]; rfl)
  rw [rm_nr] at this
  exact absurd this (by simp)

lemma sqc_none :
    IsSquareCancellable (reesMatrixSemigroup T I Λ P).toSemigroup none := by
  rw [sqc_iff]
  exact ⟨fun _ _ _ => rfl, fun x y _ => by rw [rm_nr, rm_nr], fun _ _ => rfl, fun x _ => rm_nr x⟩

end R2

def liftMap {I Λ A B : Type} (f : A → B) : Option (I × A × Λ) → Option (I × B × Λ) :=
  Option.map (fun x => (x.1, f x.2.1, x.2.2))

lemma liftMap_mul {T : OMA.S_mo_200721.Semigroup} {G : OMA.S_mo_200721.Group} {I Λ : Type}
    (P : Λ → I → Option T.Carrier) (ιT : SemigroupHom T G.toSemigroup)
    (a b : Option (I × T.Carrier × Λ)) :
    liftMap ιT.toFun (reesMul T P a b) =
      reesMul G.toSemigroup (fun l i => (P l i).map ιT.toFun) (liftMap ιT.toFun a) (liftMap ιT.toFun b) := by
  rcases a with _ | ⟨i, g, l⟩
  · rfl
  rcases b with _ | ⟨j, h, m⟩
  · rw [rm_nr]; exact (rm_nr _).symm
  cases hP : P l j with
  | none =>
    rw [rm_sn hP]
    exact (rm_sn (by simp [hP])).symm
  | some p =>
    rw [rm_ss hP]
    refine Eq.trans ?_ (rm_ss (p := ιT.toFun p) (by simp [hP])).symm
    simp [liftMap, ιT.map_mul]

theorem p3b (T : OMA.S_mo_200721.Semigroup) (t0 : T.Carrier) (I Λ : Type) (P : Λ → I → Option T.Carrier)
    (hc : IsCancellative T) (ho : IsLeftOre T) (hP : IsRegularMatrix P) :
      ∃ (G : OMA.S_mo_200721.Group) (ιT : SemigroupHom T G.toSemigroup)
        (ι : Semigroup0Hom (reesMatrixSemigroup T I Λ P)
          (reesMatrixSemigroup G.toSemigroup I Λ (fun l i => (P l i).map ιT.toFun))),
        (∀ x y : T.Carrier, ιT.toFun x = ιT.toFun y → x = y) ∧
        IsRegularMatrix (fun l i => (P l i).map ιT.toFun) ∧
        IsStraightLeftOrder (reesMatrixSemigroup T I Λ P)
          (reesMatrixSemigroup G.toSemigroup I Λ (fun l i => (P l i).map ιT.toFun)) ι := by
  obtain ⟨G, ιT, hinj, hsurj⟩ := p2 T t0 hc ho
  let _ := toMG G
  have e : ∀ x y : G.Carrier, G.mul x y = x * y := fun _ _ => rfl
  have e' : ∀ x y : G.Carrier, G.toSemigroup.mul x y = x * y := fun _ _ => rfl
  have ei : ∀ x : G.Carrier, G.inv x = x⁻¹ := fun _ => rfl
  have hreg : IsRegularMatrix (fun l i => (P l i).map ιT.toFun) := by
    refine ⟨fun l => ?_, fun i => ?_⟩
    · obtain ⟨i, t, h⟩ := hP.1 l; exact ⟨i, ιT.toFun t, by simp [h]⟩
    · obtain ⟨l, t, h⟩ := hP.2 i; exact ⟨l, ιT.toFun t, by simp [h]⟩
  have hinv := fun i g p l h => ((p1c G I Λ i l (fun l i => (P l i).map ιT.toFun) hreg).2.2.2.2 i g p l h)
  have hQ : ∀ x y, (reesMatrixSemigroup G.toSemigroup I Λ (fun l i => (P l i).map ιT.toFun)).mul x y =
      reesMul G.toSemigroup (fun l i => (P l i).map ιT.toFun) x y := fun _ _ => rfl
  let ι : Semigroup0Hom (reesMatrixSemigroup T I Λ P)
      (reesMatrixSemigroup G.toSemigroup I Λ (fun l i => (P l i).map ιT.toFun)) :=
    ⟨liftMap ιT.toFun, rfl, liftMap_mul P ιT⟩
  have hL : ∀ i t l, ι.toFun (some (i, t, l)) =
      (some (i, ιT.toFun t, l) : (reesMatrixSemigroup G.toSemigroup I Λ
        (fun l i => (P l i).map ιT.toFun)).Carrier) :=
    fun _ _ _ => rfl
  refine ⟨G, ιT, ι, hinj, hreg, ?_, ?_, ?_⟩
  · rintro (_ | ⟨i, g, l⟩) (_ | ⟨j, h, m⟩) hxy
    · rfl
    · have h0 : (none : Option (I × G.Carrier × Λ)) = some (j, ιT.toFun h, m) := hxy.trans (hL _ _ _)
      exact absurd h0 (by simp)
    · have h0 : (some (i, ιT.toFun g, l) : Option (I × G.Carrier × Λ)) = none := (hL _ _ _).symm.trans hxy
      exact absurd h0 (by simp)
    · have h' : (i, ιT.toFun g, l) = (j, ιT.toFun h, m) := Option.some.inj hxy
      simp only [Prod.mk.injEq] at h'
      obtain ⟨rfl, h2, rfl⟩ := h'
      rw [hinj _ _ h2]
  · rintro (_ | ⟨i, t, l⟩) hs
    · exact ⟨none, rfl, rfl, rfl⟩
    · cases h : P l i with
      | none => exact absurd hs (not_sqc h)
      | some p => exact ⟨_, hinv i (ιT.toFun t) (ιT.toFun p) l (by simp [h])⟩
  · rintro (_ | ⟨i, g, l⟩)
    · exact ⟨none, none, none, sqc_none, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩
    obtain ⟨l0, p, hp⟩ := hP.2 i
    obtain ⟨a, b, hab⟩ := hsurj (G.mul (ιT.toFun p) g)
    have hp' : (fun l i => (P l i).map ιT.toFun) l0 i = some (ιT.toFun p) := by simp [hp]
    refine ⟨some (i, a, l0), some (i, b, l), _, sqc_of hc hp, hinv i (ιT.toFun a) (ιT.toFun p) l0 hp', ?_, ?_⟩
    · rw [hL, hL, qm_ss (P := fun l i => (P l i).map ιT.toFun) hp', qm_ss (P := fun l i => (P l i).map ιT.toFun) hp']
      simp only [e, ei]
      apply sx; group
    · rw [hL, qm_ss (P := fun l i => (P l i).map ιT.toFun) hp']
      simp only [e, ei] at hab ⊢
      apply sx
      calc g = (ιT.toFun p)⁻¹ * (ιT.toFun p * g) := by group
        _ = _ := by rw [hab]; group

abbrev NatS : OMA.S_mo_200721.Semigroup where
  Carrier := ℕ
  mul a b := a + b
  mul_assoc := Nat.add_assoc

def PB : Bool → Bool → Option NatS.Carrier := fun l i => if l = i then some 0 else none

theorem p4b : ∃ (S : Semigroup0) (G : OMA.S_mo_200721.Group) (P : Bool → Bool → Option G.Carrier)
       (ι : Semigroup0Hom S (reesMatrixSemigroup G.toSemigroup Bool Bool P)),
      IsRegularMatrix P ∧
      IsStraightLeftOrder S (reesMatrixSemigroup G.toSemigroup Bool Bool P) ι ∧
      (∃ x y : S.Carrier, S.mul x y ≠ S.mul y x) ∧
      (∃ x : S.Carrier, x ≠ S.zero ∧ S.mul x x = S.zero) ∧
      ¬ IsRegular S.toSemigroup := by
  have hc : IsCancellative NatS :=
    ⟨fun a x y h => Nat.add_left_cancel h, fun a x y h => Nat.add_right_cancel h⟩
  have ho : IsLeftOre NatS := fun a b => ⟨b, a, Nat.add_comm b a⟩
  have hP : IsRegularMatrix PB :=
    ⟨fun l => ⟨l, 0, by simp [PB]⟩, fun i => ⟨i, 0, by simp [PB]⟩⟩
  obtain ⟨G, ιT, ι, -, hreg, hst⟩ := p3b NatS (0 : ℕ) Bool Bool PB hc ho hP
  have htt : PB true true = some 0 := by simp [PB]
  have hft : PB false true = none := by simp [PB]
  refine ⟨reesMatrixSemigroup NatS Bool Bool PB, G, _, ι, hreg, hst,
    ⟨some (true, 0, true), some (true, 0, false), ?_⟩, ⟨some (true, 0, false), ?_, ?_⟩, ?_⟩
  · rw [qm_ss htt, qm_sn hft]; intro h; cases h
  · show (some (true, (0 : ℕ), false) : Option (Bool × ℕ × Bool)) ≠ none
    intro h; cases h
  · exact qm_sn hft
  · intro h
    obtain ⟨x, hx⟩ := h (some (true, 1, true))
    rcases x with _ | ⟨j, u, m⟩
    · change reesMul NatS PB (reesMul NatS PB (some (true, 1, true)) none)
        (some (true, 1, true)) = some (true, 1, true) at hx
      rw [rm_nr, rm_nl] at hx; cases hx
    · change reesMul NatS PB (reesMul NatS PB (some (true, 1, true)) (some (j, u, m)))
        (some (true, 1, true)) = some (true, 1, true) at hx
      have htf : PB true false = none := by simp [PB]
      cases j
      · rw [rm_sn htf, rm_nl] at hx; cases hx
      cases m
      · rw [rm_ss htt, rm_sn hft] at hx; cases hx
      · rw [rm_ss htt, rm_ss htt] at hx
        simp only [Option.some.injEq, Prod.mk.injEq] at hx
        have := hx.2.1
        change 1 + 0 + u + 0 + 1 = 1 at this
        omega
lemma qm_nr' {T : OMA.S_mo_200721.Semigroup} {I Λ : Type} {P : Λ → I → Option T.Carrier}
    (x : (reesMatrixSemigroup T I Λ P).Carrier) :
    (reesMatrixSemigroup T I Λ P).mul x none = none := rm_nr x

lemma sqc_transfer (S Q : Semigroup0) (ι : Semigroup0Hom S Q)
    (hinj : ∀ x y, ι.toFun x = ι.toFun y → x = y) (x : S.Carrier)
    (h : IsSquareCancellable Q.toSemigroup (ι.toFun x)) : IsSquareCancellable S.toSemigroup x := by
  have hm : ∀ a b, ι.toFun (S.mul a b) = Q.mul (ι.toFun a) (ι.toFun b) := ι.map_mul
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun u v huv => hinj _ _ ?_, fun u v huv => hinj _ _ ?_, fun u hu => hinj _ _ ?_,
    fun u hu => hinj _ _ ?_⟩
  · rw [hm, hm]; apply h1; simp only [← hm]; rw [huv]
  · rw [hm, hm]; apply h2; simp only [← hm]; rw [huv]
  · rw [hm]; apply h3; simp only [← hm]; rw [hu]
  · rw [hm]; apply h4; simp only [← hm]; rw [hu]

lemma ginv_none (G : OMA.S_mo_200721.Group) (I Λ : Type) (P : Λ → I → Option G.Carrier)
    (y : Option (I × G.Carrier × Λ))
    (h : IsGroupInv (reesMatrixSemigroup G.toSemigroup I Λ P).toSemigroup none y) : y = none := by
  have h2 : reesMul G.toSemigroup P (reesMul G.toSemigroup P y none) y = y := h.2.1
  rw [rm_nr, rm_nl] at h2
  exact h2.symm

lemma ginv_some (G : OMA.S_mo_200721.Group) (I Λ : Type) (P : Λ → I → Option G.Carrier)
    (hP : IsRegularMatrix P) (i : I) (g : G.Carrier) (l : Λ)
    (y : Option (I × G.Carrier × Λ))
    (h : IsGroupInv (reesMatrixSemigroup G.toSemigroup I Λ P).toSemigroup (some (i, g, l)) y) :
    ∃ p, P l i = some p ∧ y = some (i, G.mul (G.mul (G.inv p) (G.inv g)) (G.inv p), l) := by
  have hc := p1c G I Λ i l P hP
  obtain ⟨p, hp⟩ := (hc.2.2.2.1 i g l).1 ⟨y, h⟩
  exact ⟨p, hp, p1a _ _ _ _ h (hc.2.2.2.2 i g p l hp)⟩

theorem p3a (S : Semigroup0) (G : OMA.S_mo_200721.Group) (I Λ : Type) (P : Λ → I → Option G.Carrier)
    (ι : Semigroup0Hom S (reesMatrixSemigroup G.toSemigroup I Λ P))
    (hP : IsRegularMatrix P) (hLO : IsLeftOrder S (reesMatrixSemigroup G.toSemigroup I Λ P) ι) :
      IsStraightLeftOrder S (reesMatrixSemigroup G.toSemigroup I Λ P) ι ∧
      IsZeroPrime S ∧
      (∀ (i : I) (l : Λ), ∃ (s : S.Carrier) (g : G.Carrier), ι.toFun s = some (i, g, l)) ∧
      (∀ (i : I) (l : Λ) (p : G.Carrier), P l i = some p →
        ∀ (a b : S.Carrier) (ga gb : G.Carrier),
          ι.toFun a = some (i, ga, l) → ι.toFun b = some (i, gb, l) →
          ∃ (u v : S.Carrier) (gu gv : G.Carrier),
            ι.toFun u = some (i, gu, l) ∧ ι.toFun v = some (i, gv, l) ∧
            S.mul u a = S.mul v b) ∧
      (∀ x : S.Carrier, x ≠ S.zero →
        (S.mul x x ≠ S.zero ↔ IsSquareCancellable S.toSemigroup x)) := by
  let _ := toMG G
  have e : ∀ x y : G.Carrier, G.mul x y = x * y := fun _ _ => rfl
  have e' : ∀ x y : G.Carrier, G.toSemigroup.mul x y = x * y := fun _ _ => rfl
  have ei : ∀ x : G.Carrier, G.inv x = x⁻¹ := fun _ => rfl
  have hinjS := hLO.1
  let ιf : S.Carrier → Option (I × G.Carrier × Λ) := ι.toFun
  have hm : ∀ a b, ιf (S.mul a b) = reesMul G.toSemigroup P (ιf a) (ιf b) := ι.map_mul
  have h0 : ιf S.zero = none := ι.map_zero
  have hnz : ∀ x, ιf x = none → x = S.zero := fun x h => hinjS _ _ (h.trans h0.symm)
  have hne : ∀ x, x ≠ S.zero → ∃ i g l, ιf x = some (i, g, l) := by
    intro x hx
    cases h : ιf x with
    | none => exact absurd (hnz _ h) hx
    | some v => obtain ⟨i, g, l⟩ := v; exact ⟨i, g, l, rfl⟩
  have hgrp : ∀ x i g l p, ιf x = some (i, g, l) → P l i = some p →
      IsSquareCancellable S.toSemigroup x := by
    intro x i g l p hx hp
    apply sqc_transfer S _ ι hinjS
    have := p1b _ _ ⟨_, (p1c G I Λ i l P hP).2.2.2.2 i g p l hp⟩
    exact cast (congrArg (IsSquareCancellable (reesMatrixSemigroup G.toSemigroup I Λ P).toSemigroup)
      hx.symm) this
  have hD : ∀ (i : I) (γ : G.Carrier) (l : Λ), ∃ (a b : S.Carrier) (g : G.Carrier) (l' : Λ) (p : G.Carrier)
      (j : I) (h r : G.Carrier),
      ιf a = some (i, g, l') ∧ P l' i = some p ∧ ιf b = some (j, h, l) ∧ P l' j = some r ∧
      γ = G.mul (G.mul (G.mul (G.mul (G.inv p) (G.inv g)) (G.inv p)) r) h := by
    intro i γ l
    obtain ⟨a, b, aInv, -, hga, hq⟩ := hLO.2.2 (some (i, γ, l))
    have hq' : (some (i, γ, l) : Option (I × G.Carrier × Λ)) = reesMul G.toSemigroup P aInv (ιf b) := hq
    have hga' : IsGroupInv (reesMatrixSemigroup G.toSemigroup I Λ P).toSemigroup (ιf a) aInv := hga
    clear hq hga
    cases ha : ιf a with
    | none =>
      rw [ha] at hga'
      rw [ginv_none G I Λ P _ hga', rm_nl] at hq'
      cases hq'
    | some v =>
      obtain ⟨i', g, l'⟩ := v
      rw [ha] at hga'
      obtain ⟨p, hp, hpa⟩ := ginv_some G I Λ P hP i' g l' aInv hga'
      rw [hpa] at hq'
      cases hb : ιf b with
      | none => rw [hb, rm_nr] at hq'; cases hq'
      | some w =>
        obtain ⟨j, h, m⟩ := w
        rw [hb] at hq'
        cases hr : P l' j with
        | none => rw [rm_sn hr] at hq'; cases hq'
        | some r =>
          rw [rm_ss hr] at hq'
          simp only [Option.some.injEq, Prod.mk.injEq] at hq'
          obtain ⟨rfl, hγ, rfl⟩ := hq'
          exact ⟨a, b, g, l', p, j, h, r, ha, hp, hb, hr, hγ⟩
  have hmeet : ∀ (i : I) (l : Λ), ∃ (s : S.Carrier) (g : G.Carrier), ιf s = some (i, g, l) := by
    intro i l
    obtain ⟨a, b, g, l', p, j, h, r, ha, hp, hb, hr, -⟩ := hD i 1 l
    exact ⟨S.mul a b, _, by rw [hm, ha, hb, rm_ss hr]⟩
  refine ⟨⟨hLO.1, hLO.2.1, ?_⟩, ?_, hmeet, ?_, ?_⟩
  · rintro (_ | ⟨i, γ, l⟩)
    · obtain ⟨a, b, aInv, hsa, hga, hq⟩ := hLO.2.2 none
      refine ⟨a, S.zero, aInv, hsa, hga, ?_, ?_⟩
      · show reesMul G.toSemigroup P (reesMul G.toSemigroup P (ιf a) aInv) (ιf S.zero) = ιf S.zero
        rw [h0, rm_nr]
      · show (none : Option (I × G.Carrier × Λ)) = reesMul G.toSemigroup P aInv (ιf S.zero)
        rw [h0]; exact (rm_nr _).symm
    · obtain ⟨a, b, g, l', p, j, h, r, ha, hp, hb, hr, hγ⟩ := hD i γ l
      have haa : ιf (S.mul a a) = some (i, G.mul (G.mul g p) g, l') := by
        rw [hm, ha, rm_ss hp]
      have hab : ιf (S.mul a b) = some (i, G.mul (G.mul g r) h, l) := by
        rw [hm, ha, hb, rm_ss hr]
      refine ⟨S.mul a a, S.mul a b,
        some (i, G.mul (G.mul (G.inv p) (G.inv (G.mul (G.mul g p) g))) (G.inv p), l'),
        hgrp _ i _ l' p haa hp, ?_, ?_, ?_⟩
      · have := (p1c G I Λ i l' P hP).2.2.2.2 i (G.mul (G.mul g p) g) p l' hp
        exact cast (congrArg (fun z => IsGroupInv (reesMatrixSemigroup G.toSemigroup I Λ P).toSemigroup z
          (some (i, G.mul (G.mul (G.inv p) (G.inv (G.mul (G.mul g p) g))) (G.inv p), l'))) haa.symm) this
      · show reesMul G.toSemigroup P (reesMul G.toSemigroup P (ιf (S.mul a a)) _) (ιf (S.mul a b)) =
          ιf (S.mul a b)
        rw [haa, hab, rm_ss hp, rm_ss hp]
        apply sx; simp only [e, e', ei]; group
      · show (some (i, γ, l) : Option (I × G.Carrier × Λ)) = reesMul G.toSemigroup P _ (ιf (S.mul a b))
        rw [hab, rm_ss hp]
        apply sx; rw [hγ]; simp only [e, e', ei]; group
  · intro x y hx hy
    obtain ⟨i, g, l, hx'⟩ := hne x hx
    obtain ⟨j, h, m, hy'⟩ := hne y hy
    obtain ⟨k, t, hk⟩ := hP.1 l
    obtain ⟨l0, t', hl0⟩ := hP.2 j
    obtain ⟨s, gs, hs⟩ := hmeet k l0
    refine ⟨s, fun hz => ?_⟩
    have := congrArg ιf hz
    rw [h0, hm, hm, hx', hs, hy', rm_ss hk, rm_ss hl0] at this
    cases this
  · intro i l p hp a b ga gb ha hb
    have ha' : ιf a = some (i, ga, l) := ha
    have hb' : ιf b = some (i, gb, l) := hb
    obtain ⟨c, d, gc, l', pc, j, hd, r, hc, hpc, hd', hr, hγ⟩ :=
      hD i (G.mul (G.mul (G.mul (G.mul ga p) gb) (G.inv ga)) (G.inv p)) l
    have hu : ιf (S.mul c d) = some (i, G.mul (G.mul gc r) hd, l) := by
      rw [hm, hc, hd', rm_ss hr]
    have hv : ιf (S.mul (S.mul c c) a) = some (i, G.mul (G.mul (G.mul (G.mul gc pc) gc) pc) ga, l) := by
      rw [hm, hm, hc, ha', rm_ss hpc, rm_ss hpc]
    refine ⟨S.mul c d, S.mul (S.mul c c) a, _, _, hu, hv, hinjS _ _ ?_⟩
    show ιf (S.mul (S.mul c d) a) = ιf (S.mul (S.mul (S.mul c c) a) b)
    rw [hm (S.mul c d) a, hm (S.mul (S.mul c c) a) b, hu, hv, ha', hb', rm_ss hp, rm_ss hp]
    apply sx
    simp only [e, e', ei] at hγ ⊢
    have key : r * hd = pc * gc * pc * (ga * p * gb * ga⁻¹ * p⁻¹) := by
      rw [hγ]; group
    calc gc * r * hd * p * ga = gc * (r * hd) * p * ga := by group
      _ = _ := by rw [key]; group
  · intro x hx
    constructor
    · intro hxx
      obtain ⟨i, g, l, hx'⟩ := hne x hx
      cases hpl : P l i with
      | none => exact absurd (hnz _ (by rw [hm, hx', rm_sn hpl])) hxx
      | some p => exact hgrp x i g l p hx' hpl
    · intro hs hxx
      have := hs.2.2.1 S.zero (by rw [hxx, S.mul_zero])
      rw [S.mul_zero] at this
      exact hx this.symm
abbrev FS : Semigroup0 where
  Carrier := Option (List Bool)
  mul x y := x.bind fun a => y.map fun b => a ++ b
  mul_assoc := by
    intro a b c
    cases a <;> cases b <;> cases c <;> simp [List.append_assoc]
  zero := none
  zero_mul _ := rfl
  mul_zero x := by cases x <;> rfl

theorem p4a : ∃ S : Semigroup0,
      IsZeroPrime S ∧
      (∀ a x y : S.Carrier, a ≠ S.zero → S.mul a x = S.mul a y → x = y) ∧
      (∀ a x y : S.Carrier, a ≠ S.zero → S.mul x a = S.mul y a → x = y) ∧
      (∃ a b : S.Carrier, a ≠ S.zero ∧ b ≠ S.zero ∧
        ∀ u v : S.Carrier, u ≠ S.zero → v ≠ S.zero → S.mul u a ≠ S.mul v b) ∧
      (∀ (G : OMA.S_mo_200721.Group) (I Λ : Type) (P : Λ → I → Option G.Carrier)
         (ι : Semigroup0Hom S (reesMatrixSemigroup G.toSemigroup I Λ P)),
        IsRegularMatrix P →
        ¬ IsLeftOrder S (reesMatrixSemigroup G.toSemigroup I Λ P) ι) := by
  refine ⟨FS, ?_, ?_, ?_, ⟨some [true], some [false], by simp, by simp, ?_⟩, ?_⟩
  · rintro (_ | x) (_ | y) hx hy
    · exact absurd rfl hx
    · exact absurd rfl hx
    · exact absurd rfl hy
    · exact ⟨some [], by simp⟩
  · rintro (_ | a) x y ha h
    · exact absurd rfl ha
    · rcases x with _ | x <;> rcases y with _ | y <;> simp_all
  · rintro (_ | a) x y ha h
    · exact absurd rfl ha
    · rcases x with _ | x <;> rcases y with _ | y <;> simp_all
  · rintro (_ | u) (_ | v) hu hv h
    · exact hu rfl
    · exact hu rfl
    · exact hv rfl
    · have h' : u ++ [true] = v ++ [false] := by simpa using h
      have := congrArg List.getLast? h'
      simp at this
  · intro G I Λ P ι hP hLO
    have H := p3a FS G I Λ P ι hP hLO
    let ιf : FS.Carrier → Option (I × G.Carrier × Λ) := ι.toFun
    have hm : ∀ a b, ιf (FS.mul a b) = reesMul G.toSemigroup P (ιf a) (ιf b) := ι.map_mul
    have h0 : ιf FS.zero = none := ι.map_zero
    have hnz : ∀ x, ιf x = none → x = FS.zero := fun x h => hLO.1 _ _ (h.trans h0.symm)
    obtain ⟨i, g, l, hx⟩ : ∃ i g l, ιf (some [true]) = some (i, g, l) := by
      cases h : ιf (some [true]) with
      | none => exact absurd (hnz _ h) (by simp)
      | some v => obtain ⟨i, g, l⟩ := v; exact ⟨i, g, l, rfl⟩
    cases hp : P l i with
    | none =>
      have := hnz (FS.mul (some [true]) (some [true])) (by rw [hm, hx, rm_sn hp])
      simp at this
    | some p =>
      have hxx : ιf (FS.mul (some [true]) (some [true])) = some (i, G.mul (G.mul g p) g, l) := by
        rw [hm, hx, rm_ss hp]
      obtain ⟨w, hw⟩ : ∃ w, ιf (FS.mul (FS.mul (some [true]) (some [false])) (some [true])) =
          some (i, w, l) := by
        have e1 := hm (FS.mul (some [true]) (some [false])) (some [true])
        have e2 := hm (some [true]) (FS.mul (some [false]) (some [true]))
        have eq := FS.mul_assoc (some [true]) (some [false]) (some [true])
        rw [hx] at e1 e2
        rcases col_of (P := P) i g l (ιf (FS.mul (some [true]) (some [false]))) with h1 | ⟨j, w1, h1⟩
        · have := hnz _ (e1.trans h1)
          simp at this
        · rcases row_of (P := P) i g l (ιf (FS.mul (some [false]) (some [true]))) with h2 | ⟨w2, m, h2⟩
          · have := hnz _ (e2.trans h2)
            simp at this
          · have := (e1.trans h1).symm.trans ((congrArg ιf eq).trans (e2.trans h2))
            simp only [Option.some.injEq, Prod.mk.injEq] at this
            obtain ⟨rfl, -, -⟩ := this
            exact ⟨w1, e1.trans h1⟩
      obtain ⟨u, v, gu, gv, hu, hv, huv⟩ := H.2.2.2.1 i l p hp _ _ _ w hxx hw
      rcases u with _ | u
      · have : ιf none = some (i, gu, l) := hu
        rw [show (none : FS.Carrier) = FS.zero from rfl, h0] at this
        cases this
      rcases v with _ | v
      · have : ιf none = some (i, gv, l) := hv
        rw [show (none : FS.Carrier) = FS.zero from rfl, h0] at this
        cases this
      have h' : u ++ [true, true] = v ++ [true, false, true] := by simpa using huv
      have := congrArg (fun L => L.reverse.tail.head?) h'
      simp at this
end OMA.X114w4

theorem OMA.solution : type_of% @OMA.S_mo_200721.main := by
  refine ⟨⟨OMA.X111w8c.p1a, OMA.X111w8c.p1b, fun G I Λ i l P hP => OMA.X111w8c.p1c G I Λ i l P hP⟩,
    OMA.X114w4.p2, fun S G I Λ P ι hP hLO => OMA.X114w4.p3a S G I Λ P ι hP hLO, OMA.X114w4.p3b,
    OMA.X114w4.p4a, OMA.X114w4.p4b, OMA.X111w8c.p4c⟩
