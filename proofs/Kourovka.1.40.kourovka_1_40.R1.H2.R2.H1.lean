import OMAReductions.R_Kourovka_1_40_kourovka_1_40_R1_H2_R2
import Mathlib

/-!
First enter each normal subgroup by projecting to its quotient.
On their abelian intersection the conjugation actions commute, hence so
do the commutator maps. Induct on the number of commutators with the
first factor needed to kill an element. Once the first factor fixes
the current element, only the second factor acts on the rest of its orbit.
-/

open Kourovka.«1.40»
open scoped commutatorElement

namespace JointEngel

variable {G : Type} [Group G]

private theorem transfer {G' : Type} [Group G'] (f : G →* G') (x y : G) (n : ℕ) :
    f (engelCommutator x y n) = engelCommutator (f x) (f y) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [engelCommutator, map_commutatorElement, ih]

private theorem inside (H : Subgroup G) (e : IsEngelGroup H)
    {x y : G} (hx : x ∈ H) (hy : y ∈ H) : ∃ n, engelCommutator x y n = 1 := by
  obtain ⟨n, hn⟩ := e ⟨y,hy⟩ ⟨x,hx⟩
  refine ⟨n, ?_⟩
  have he := congrArg H.subtype hn
  rw [transfer, map_one] at he
  exact he

private theorem joinSteps (x y : G) (a b : ℕ) :
    engelCommutator x y (a + b) = engelCommutator (engelCommutator x y a) y b := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg (fun z => ⁅z,y⁆) ih

private def act (g x : G) := g * x * g⁻¹

private theorem delta (x y : G) : ⁅x, y⁆ = x * (act y x)⁻¹ := by
  rw [commutatorElement_def, act]
  group

private theorem step_mem {N : Subgroup G} [hn : N.Normal] {x : G} (hx : x ∈ N)
    (y : G) : ⁅x,y⁆ ∈ N := by
  rw [delta]
  exact N.mul_mem hx (N.inv_mem (hn.conj_mem x hx y))

private theorem stay {N : Subgroup G} [N.Normal] {x : G} (hx : x ∈ N)
    (y : G) (n : ℕ) : engelCommutator x y n ∈ N := by
  induction n with
  | zero => exact hx
  | succ n ih => exact step_mem ih y

private theorem enter (H K : Subgroup G) [H.Normal] [K.Normal]
    (hK : IsEngelGroup K) (hs : H ⊔ K = ⊤) (x y : G) :
    ∃ n, engelCommutator x y n ∈ H := by
  let f := QuotientGroup.mk' H
  have lift (g : G) : ∃ z ∈ K, f g = f z := by
    obtain ⟨u,hu,v,hv,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp
      (show g ∈ H ⊔ K by rw [hs]; trivial)
    have hf : f u = 1 := (QuotientGroup.eq_one_iff u).mpr hu
    exact ⟨v, hv, by rw [map_mul, hf, one_mul]⟩
  obtain ⟨a,ha,hx⟩ := lift x
  obtain ⟨b,hb,hy⟩ := lift y
  obtain ⟨n,hn⟩ := inside K hK ha hb
  refine ⟨n,(QuotientGroup.eq_one_iff _).mp ?_⟩
  change f (engelCommutator x y n) = 1
  rw [transfer, hx, hy, ← transfer, hn, map_one]

private theorem actions {H K : Subgroup G} [hH : H.Normal] [hK : K.Normal]
    (ab : ∀ a ∈ H ⊓ K, ∀ b ∈ H ⊓ K, a * b = b * a)
    {x h k : G} (hx : x ∈ H ⊓ K) (hh : h ∈ H) (hk : k ∈ K) :
    act h (act k x) = act k (act h x) := by
  have hm : ⁅h,k⁆ ∈ H ⊓ K := by
    refine ⟨step_mem hh k, ?_⟩
    rw [commutatorElement_def]
    exact K.mul_mem (hK.conj_mem k hk h) (K.inv_mem hk)
  have hr : act k (act h x) ∈ H ⊓ K :=
    (inferInstance : (H ⊓ K).Normal).conj_mem _
      ((inferInstance : (H ⊓ K).Normal).conj_mem x hx h) k
  calc
    _ = ⁅h,k⁆ * act k (act h x) * ⁅h,k⁆⁻¹ := by
      simp only [act, commutatorElement_def]
      group
    _ = _ := by rw [ab _ hm _ hr, mul_inv_cancel_right]

private theorem interchange {N : Subgroup G} [hn : N.Normal]
    (ab : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a)
    {x u v : G} (hx : x ∈ N) (eq : act u (act v x) = act v (act u x)) :
    ⁅⁅x,v⁆,u⁆ = ⁅⁅x,u⁆,v⁆ := by
  have conjMem (g : G) {z : G} (hz : z ∈ N) : act g z ∈ N := hn.conj_mem z hz g
  have expand (a b : G) :
      ⁅⁅x,b⁆,a⁆ = x * (act a (act b x) * ((act b x)⁻¹ * (act a x)⁻¹)) := by
    calc
      _ = x * (((act b x)⁻¹ * act a (act b x)) * (act a x)⁻¹) := by
        simp only [commutatorElement_def, act]
        group
      _ = _ := by
        rw [ab _ (N.inv_mem (conjMem b hx)) _ (conjMem a (conjMem b hx)), mul_assoc]
  rw [expand u v, expand v u, eq, ab _ (N.inv_mem (conjMem v hx)) _ (N.inv_mem (conjMem u hx))]

private theorem act_mul (a b x : G) : act (a*b) x = act a (act b x) := by
  simp only [act]
  group

private theorem finishIntersection {H K : Subgroup G} [H.Normal] [K.Normal]
    (ab : ∀ a ∈ H ⊓ K, ∀ b ∈ H ⊓ K, a * b = b * a)
    (eK : IsEngelGroup K) {h k : G} (hh : h ∈ H) (hk : k ∈ K)
    (x : G) (hx : x ∈ H ⊓ K) (n : ℕ) (hn : engelCommutator x h n = 1) :
    ∃ m, engelCommutator x (h*k) m = 1 := by
  have switch (z : G) (hz : z ∈ H ⊓ K) (i : ℕ) :
      ⁅engelCommutator z (h*k) i,h⁆ = engelCommutator ⁅z,h⁆ (h*k) i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      let w := engelCommutator z (h*k) i
      have hw : w ∈ H ⊓ K := stay hz _ _
      have eq : act h (act (h*k) w) = act (h*k) (act h w) := by
        rw [act_mul, act_mul, actions ab hw hh hk]
      exact (interchange ab hw eq).trans (congrArg (fun t => ⁅t,h*k⁆) ih)
  induction n generalizing x with
  | zero => exact ⟨0, hn⟩
  | succ n ih =>
    have rest : engelCommutator ⁅x,h⁆ h n = 1 := by
      have he := joinSteps x h 1 n
      rw [Nat.add_comm] at he
      exact he.symm.trans hn
    obtain ⟨a,ha⟩ := ih _ (step_mem hx h) rest
    let z := engelCommutator x (h*k) a
    have hz : z ∈ H ⊓ K := stay hx _ _
    have hfix : ⁅z,h⁆ = 1 := (switch x hx a).trans ha
    have fix (i : ℕ) : ⁅engelCommutator z (h*k) i,h⁆ = 1 := by
      rw [switch z hz, hfix]
      induction i with
      | zero => rfl
      | succ i hi => simp [engelCommutator, hi, commutatorElement_def]
    have reduce (i : ℕ) : engelCommutator z (h*k) i = engelCommutator z k i := by
      induction i with
      | zero => rfl
      | succ i hi =>
        let w := engelCommutator z (h*k) i
        have hw : w ∈ H ⊓ K := stay hz _ _
        have hw' : act h w = w := by
          have hc : w * h = h * w := commutatorElement_eq_one_iff_mul_comm.mp (fix i)
          rw [act, ← hc, mul_inv_cancel_right]
        change ⁅w,h*k⁆ = ⁅engelCommutator z k i,k⁆
        rw [← hi, delta, delta, act_mul, actions ab hw hh hk, hw']
    obtain ⟨b,hb⟩ := inside K eK hz.2 hk
    exact ⟨a+b, (joinSteps x (h*k) a b).trans ((reduce b).trans hb)⟩

end JointEngel

open JointEngel

theorem OMA.solution : OMA.R_Kourovka_1_40_kourovka_1_40_R1_H2_R2.H1 := by
  intro G _ H K hH hK eH eK hs _ ab y x
  obtain ⟨h,hh,k,hk,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp
    (show y ∈ H ⊔ K by rw [hs]; trivial)
  obtain ⟨a,ha⟩ := enter H K eK hs x (h*k)
  obtain ⟨b,hb⟩ := enter K H eH ((sup_comm K H).trans hs)
    (engelCommutator x (h*k) a) (h*k)
  let z := engelCommutator x (h*k) (a+b)
  have hz : z ∈ H ⊓ K := by
    unfold z
    rw [joinSteps]
    exact ⟨stay ha _ _, hb⟩
  obtain ⟨n,hn⟩ := inside H eH hz.1 hh
  obtain ⟨m,hm⟩ := finishIntersection ab eK hh hk z hz n hn
  exact ⟨a+b+m, (joinSteps _ _ (a+b) m).trans hm⟩
