import FormalConjectures.Arxiv.«2605.12342».Conjecture1

/- Verify the six-element dihedral carriers directly. They contain either
two given generators, or an even generator and an odd generator. The original
dihedral proof is credited to @jlgmaarav. -/

-- Previous shortenings: @MMexicann and @mnewlin; original proof @jlgmaarav (#538).
-- Builds on @bouchetcyril-commits and @A1wace-dev. See also #407002 for cancellation.
open Equiv Equiv.Perm Arxiv.«2605.12342»

lemma mem_gamma_gen {m n : ℕ} {x : Perm (Fin m) × Perm (Fin n)} :
    x ∈ Arxiv.«2605.12342».gammaSubgroup m n ↔ sign x.1 = sign x.2 := by
  simp [gammaSubgroup, signDiffHom, mul_eq_one_iff_eq_inv]

namespace OMA.Rank33

open Equiv Equiv.Perm Arxiv.«2605.12342»

abbrev G := Perm (Fin 3) × Perm (Fin 3)
abbrev IsEv (x : G) := sign x.1 = 1 ∧ sign x.2 = 1
abbrev IsOd (x : G) := sign x.1 = -1 ∧ sign x.2 = -1

def entries (r a : G) : List G := [1, a, a * a, r, r * a, r * a * a]

set_option maxRecDepth 4096 in
theorem checked : ∀ r a : G, IsOd r → IsEv a →
    (entries r a).all (fun x => decide (x⁻¹ ∈ entries r a)) = true ∧
    (entries r a).all (fun x => (entries r a).all (fun y => decide (x * y ∈ entries r a))) = true ∧
    ∃ b : G, IsEv b ∧ b ∉ entries r a := by decide +kernel


lemma odd_exists : ∃ r : G, IsOd r := by decide

lemma signs (x : gammaSubgroup 3 3) : IsEv x.val ∨ IsOd x.val := by
  have hx := mem_gamma_gen.mp x.property
  cases Int.units_eq_one_or (sign x.val.1) <;> simp_all [IsEv, IsOd]

def evenPart : Subgroup G :=
  sign.ker.prod sign.ker


lemma proper (L : Subgroup G) (u v : gammaSubgroup 3 3) (hu : u.val ∈ L) (hv : v.val ∈ L)
    (b : gammaSubgroup 3 3) (hb : b.val ∉ L) : Subgroup.closure {u, v} ≠ ⊤ := by
  intro h
  have hle : Subgroup.closure {u, v} ≤ L.comap (gammaSubgroup 3 3).subtype := by
    exact (Subgroup.closure_le _).2 (Set.pair_subset_iff.2 ⟨hu, hv⟩)
  exact hb (hle (h ▸ Subgroup.mem_top b))

lemma dihedral_case (r a : G) (hr : IsOd r) (ha : IsEv a)
    {u v : gammaSubgroup 3 3} (hu : u.val ∈ entries r a) (hv : v.val ∈ entries r a) :
    Subgroup.closure {u, v} ≠ ⊤ := by
  obtain ⟨hi, hm, b, hb, hn⟩ := checked r a hr ha
  simp only [List.all_eq_true, decide_eq_true_eq] at hi hm
  let L : Subgroup G := {
    carrier := {x | x ∈ entries r a}
    one_mem' := by simp [entries]
    mul_mem' := fun {_ _} hx hy => hm _ hx _ hy
    inv_mem' := fun {_} hx => hi _ hx }
  exact proper L u v hu hv
    ⟨b, mem_gamma_gen.mpr (hb.1.trans hb.2.symm)⟩ hn

end OMA.Rank33

open OMA.Rank33 Equiv.Perm in
lemma rank33 : ∀ u v : Arxiv.«2605.12342».gammaSubgroup 3 3,
    Subgroup.closure {u, v} ≠ ⊤ := by
  intro u v
  rcases signs u with hue | huo <;> rcases signs v with hve | hvo
  · obtain ⟨b, hb⟩ := odd_exists
    refine proper evenPart u v hue hve ⟨b, mem_gamma_gen.mpr (hb.1.trans hb.2.symm)⟩ ?_
    intro he
    simpa [evenPart, hb.1] using he.1
  · apply dihedral_case _ _ hvo hue <;> simp [entries]
  · apply dihedral_case _ _ huo hve <;> simp [entries]
  · have ha : IsEv (u.val⁻¹ * v.val) := by
      simp [IsEv, Equiv.Perm.sign_mul, huo.1, huo.2, hvo.1, hvo.2]
    apply dihedral_case _ _ huo ha <;> simp [entries]

def pairIdx (a b : Fin 4) : Fin 3 := ⟨((a.val ^^^ b.val) + 2) % 3, Nat.mod_lt _ (by norm_num)⟩

def phiFun (σ : Perm (Fin 4)) (i : Fin 3) : Fin 3 :=
  pairIdx (σ 0) (σ i.succ)

lemma phiFun_left : ∀ σ : Perm (Fin 4), ∀ i, phiFun σ⁻¹ (phiFun σ i) = i := by decide


def phiPerm (σ : Perm (Fin 4)) : Perm (Fin 3) :=
  ⟨phiFun σ, phiFun σ⁻¹, phiFun_left σ, fun i => by simpa using phiFun_left σ⁻¹ i⟩

lemma phiFun_mul : ∀ σ τ : Perm (Fin 4), ∀ i, phiFun (σ * τ) i = phiFun σ (phiFun τ i) := by
  decide

def phi : Perm (Fin 4) →* Perm (Fin 3) where
  toFun := phiPerm
  map_one' := by ext i; revert i; decide
  map_mul' σ τ := by ext i; exact congrArg Fin.val (phiFun_mul σ τ i)

lemma phi_sign : ∀ σ : Perm (Fin 4), sign (phiPerm σ) = sign σ := by decide

lemma phi_surj : ∀ π : Perm (Fin 3), ∃ σ : Perm (Fin 4), phiPerm σ = π := by decide

/-- If a surjective homomorphism maps `Γ` onto `Γ_{3⊕3}`, then `Γ` is not 2-generated either. -/
lemma transfer {H : Type*} [Group H] (f : H →* Arxiv.«2605.12342».gammaSubgroup 3 3)
    (hf : Function.Surjective f) (h₁ h₂ : H) : Subgroup.closure {h₁, h₂} ≠ ⊤ := by
  intro htop
  apply rank33 (f h₁) (f h₂)
  have := congrArg (Subgroup.map f) htop
  rw [MonoidHom.map_closure, Set.image_pair, Subgroup.map_top_of_surjective f hf] at this
  exact this

/-- `(σ, τ) ↦ (φ σ, φ τ)` maps `Γ_{4⊕4}` onto `Γ_{3⊕3}`. -/
noncomputable def psi : gammaSubgroup 4 4 →* gammaSubgroup 3 3 :=
  ((phi.prodMap phi).comp (gammaSubgroup 4 4).subtype).codRestrict _
    (fun x => mem_gamma_gen.mpr (by
      change sign (phiPerm x.1.1) = sign (phiPerm x.1.2)
      simpa only [phi_sign] using mem_gamma_gen.mp x.2))

lemma psi_surj : Function.Surjective psi := by
  rintro ⟨⟨π₁, π₂⟩, hπ⟩
  have hs := mem_gamma_gen.mp hπ
  obtain ⟨σ, hσ⟩ := phi_surj π₁
  obtain ⟨τ, hτ⟩ := phi_surj π₂
  refine ⟨⟨(σ, τ), mem_gamma_gen.mpr ?_⟩, ?_⟩
  · show sign σ = sign τ
    rw [← phi_sign, hσ, ← phi_sign τ, hτ]; exact hs
  · apply Subtype.ext
    show (phiPerm σ, phiPerm τ) = (π₁, π₂)
    rw [hσ, hτ]

theorem OMA.solution : type_of% @Arxiv.«2605.12342».conjecture_1.variants.rank_4_4 :=
  fun h₁ h₂ => transfer psi psi_surj h₁ h₂
