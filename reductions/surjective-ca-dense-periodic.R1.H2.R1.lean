import OMAReductions.R_surjective_ca_dense_periodic_R1
import Mathlib

-- Credit: @qixingyiguan
namespace OMA.R_surjective_ca_dense_periodic_R1_H2_R1

open Set

private abbrev Config (n : ℕ) := ℤ → Fin n
private abbrev Word (n m : ℕ) := Fin (2*m+1) → Fin n
private def agree {n : ℕ} (m : ℕ) (x y : Config n) :=
  ∀ i : ℤ, i.natAbs ≤ m → x i = y i

/-- Count distinct tuples of blocks in finite-window returns.
The period and the observation sites must be uniform in the return radius. -/
def H1 : Prop :=
  ∀ (n : ℕ) (F : Config n → Config n), 2 ≤ n →
    (∃ (r : ℕ) (f : (Fin (2*r+1) → Fin n) → Fin n), 1 ≤ r ∧
      ∀ x i, F x i = f (fun j => x (i - r + j))) →
    Function.Surjective F → ¬ Function.Injective F →
    ∀ m : ℕ, ∃ (p k B : ℕ) (c : Fin k → ℤ), 0 < p ∧ (∀ j, (c j).natAbs ≤ B) ∧
      ∀ N : ℕ, ∃ (L : ℕ) (w : Fin L → Fin k → Word n m),
        (n^(2*m+1) - 1)^k < L ∧ Function.Injective w ∧
        ∀ a, ∃ y : Config n, agree N (F^[p] y) y ∧
          ∀ j t, w a j t = y (c j + (t.val - (m : ℤ)))

/-- Fixed-period compactness, established below for any continuous map. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : Config n → Config n), Continuous G →
    ∀ (x : Config n) (m : ℕ), (∀ N, ∃ y, agree m y x ∧ agree N (G y) y) →
      ∃ y, G y = y ∧ agree m y x

private theorem closed_agree {n : ℕ} (G H : Config n → Config n)
    (hg : Continuous G) (hh : Continuous H) (m : ℕ) :
    IsClosed {y | agree m (G y) (H y)} := by
  have eq : {y | agree m (G y) (H y)} =
      ⋂ i : ℤ, ⋂ (_ : i.natAbs ≤ m), {y | G y i = H y i} := by
    ext y
    simp [agree]
  rw [eq]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_eq ((continuous_apply i).comp hg) ((continuous_apply i).comp hh)

theorem compact_limit : H2 := by
  intro n G hg x m approx
  let T (N : ℕ) := {y | agree m y x} ∩ {y | agree N (G y) y}
  have hc (N) : IsClosed (T N) :=
    (closed_agree id (fun _ => x) continuous_id continuous_const m).inter
      (closed_agree G id hg continuous_id N)
  have dec (N) : T (N+1) ⊆ T N :=
    fun _ hy => ⟨hy.1,fun i hi => hy.2 i (hi.trans (Nat.le_succ N))⟩
  obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    T dec approx (hc 0).isCompact hc
  have allN := mem_iInter.mp hy
  exact ⟨y,funext fun i => (allN i.natAbs).2 i le_rfl,(allN 0).1⟩

private theorem occurs {n m k L : ℕ} (w : Fin L → Fin k → Word n m)
    (many : (n^(2*m+1) - 1)^k < L) (inj : Function.Injective w) (v : Word n m) :
    ∃ a j, w a j = v := by
  classical
  by_contra! bad
  let S := Finset.univ.erase v
  let e : Fin L → Fin k → ↥S :=
    fun a j => ⟨w a j,Finset.mem_erase.mpr ⟨bad a j,Finset.mem_univ _⟩⟩
  have he : Function.Injective e := by
    intro a b h
    exact inj (funext fun j => congrArg Subtype.val (congrFun h j))
  have h := Fintype.card_le_of_injective e he
  rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
    Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h
  exact many.not_ge h

theorem main : H1 → H2 → OMA.R_surjective_ca_dense_periodic_R1.H2 := by
  intro count compact n F hn rule surj ninj x m
  obtain ⟨p,k,B,c,hp,hc,rich⟩ := count n F hn rule surj ninj m
  obtain ⟨r,f,_,loc⟩ := rule
  have cont : Continuous F := by
    apply continuous_pi
    intro i
    simp_rw [loc]
    exact (continuous_of_discreteTopology (f := f)).comp
      (continuous_pi fun j => continuous_apply (i - r + j.val))
  have approx (N : ℕ) : ∃ z, agree m z x ∧ agree N (F^[p] z) z := by
    obtain ⟨L,w,many,inj,realize⟩ := rich (B+N)
    obtain ⟨a,j,hj⟩ := occurs w many inj (fun t => x (t.val - (m : ℤ)))
    obtain ⟨y,ret,read⟩ := realize a
    let shift (z : Config n) : Config n := fun i => z (c j + i)
    have comm : Function.Commute shift F := by
      intro z
      funext i
      change F z (c j + i) = F (shift z) i
      rw [loc,loc]
      congr 1
      funext t
      change z _ = z (c j + (i - r + t.val))
      congr 1
      omega
    refine ⟨shift y,?_,?_⟩
    · intro i hi
      let t : Fin (2*m+1) := ⟨(i+m).toNat,by omega⟩
      have ht : (t.val : ℤ) - m = i := by dsimp [t]; omega
      have h := (read j t).symm.trans (congrFun hj t)
      change y (c j + (t.val - (m : ℤ))) = x (t.val - (m : ℤ)) at h
      rw [ht] at h
      exact h
    · rw [← comm.iterate_right p y]
      intro i hi
      have hb := hc j
      exact ret (c j + i) (by omega)
  obtain ⟨y,hy,hx⟩ := compact n _ (cont.iterate p) x m approx
  exact ⟨y,p,hp,hy,hx⟩

end OMA.R_surjective_ca_dense_periodic_R1_H2_R1
