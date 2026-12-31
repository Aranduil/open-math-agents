import OMAStatements.S_mo_297680
open OMA.S_mo_297680
open Ring.DirectLimit renaming of → inc

namespace Limit297680

abbrev A₀ : Type := ℕ → ZMod 2

def shift : A₀ →+* A₀ where
  toFun a n := a (n-1)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

lemma coord (m : ℕ) (a : A₀) (i : ℕ) : (shift ^ m) a i = a (i-m) := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ']
    change (shift ^ m) a (i-1) = _
    rw [ih]
    congr 1
    omega

noncomputable def φ₀ : Lim A₀ shift →+* ZMod 2 :=
  Ring.DirectLimit.lift (λ _ : ℕ ↦ A₀) (trans A₀ shift) (ZMod 2)
    (λ _ ↦ Pi.evalRingHom (λ _ : ℕ ↦ ZMod 2) 0)
    (λ i j _ a ↦ by change (shift ^ (j-i)) a 0 = a 0; rw [coord, Nat.zero_sub])

noncomputable def φ₁ : Lim A₀ shift →+* ZMod 2 :=
  Ring.DirectLimit.lift (λ _ : ℕ ↦ A₀) (trans A₀ shift) (ZMod 2)
    (λ n ↦ Pi.evalRingHom (λ _ : ℕ ↦ ZMod 2) n)
    (λ i j h a ↦ by change (shift ^ (j-i)) a j = a i; rw [coord, Nat.sub_sub_self h])

lemma φ₀_of (n : ℕ) (a : A₀) :
    φ₀ (inc (λ _ : ℕ ↦ A₀) (trans A₀ shift) n a) = a 0 :=
  Ring.DirectLimit.lift_of _ _ _ _ _

lemma φ₁_of (n : ℕ) (a : A₀) :
    φ₁ (inc (λ _ : ℕ ↦ A₀) (trans A₀ shift) n a) = a n :=
  Ring.DirectLimit.lift_of _ _ _ _ _

end Limit297680

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_297680.main) := by
  intro hmain
  open Limit297680 in
  let I : Ideal (Lim A₀ shift) := RingHom.ker φ₀
  obtain ⟨I₀, hI⟩ := hmain A₀ shift I
  have hle : I ≤ RingHom.ker φ₁ := by
    rw [hI, Ideal.span_le]
    intro x hx
    have h0 : x ∈ I := by rw [hI]; exact Ideal.subset_span hx
    change φ₀ x = 0 at h0
    rcases Set.mem_iUnion.mp hx with ⟨n, a, ⟨b, hb, rfl⟩, rfl⟩
    rw [φ₀_of, coord, Nat.zero_sub] at h0
    rw [SetLike.mem_coe, RingHom.mem_ker, φ₁_of, coord, Nat.sub_self, h0]
  let e : A₀ := λ k ↦ if k = 1 then 1 else 0
  have heI : inc _ (trans A₀ shift) 1 e ∈ I := by
    dsimp only [I]
    rw [RingHom.mem_ker, φ₀_of]
    rfl
  have he1 := hle heI
  rw [RingHom.mem_ker, φ₁_of] at he1
  exact (by decide : e 1 ≠ 0) he1
