import OMAReductions.R_mo_351323_R1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Global dimension bounded by Frobenius dimension

The coordinate description of the homomorphism space is due to @darad124's merged
proof of mo-351323.R1.H2 (PR #173501). Only the injection of the free coordinates
into the space is needed here.

If every projective has length at least two, the widths sum to at least twice the
period. After that many syzygies both endpoints lie on periodic orbits modulo the
period, where terminality pulls back. At a simple projective we can cut the period.
Every increase of the endpoint map consumes a positive width within that interval.
-/

section
open OMA.S_mo_351323 Function

def cells (f : ℤ → ℤ) (i : ℤ) := Finset.Ico (max (f i - 1) (f (i-1))) (f (f i-1))
def width (f : ℤ → ℤ) (i : ℤ) := (cells f i).card

open Classical in
noncomputable def coordMap (K : Type) [Field K] {n : ℕ} (a : Presentation n) :
    (↥((Finset.Ico 0 (n:ℤ)).sigma fun i => cells a.stop (i+1)) → K) →ₗ[K] Fin n → ℤ → ℤ → K :=
  LinearMap.pi fun r => LinearMap.pi fun j => LinearMap.pi fun t =>
    if h : j ∈ cells a.stop (r.val+1) ∧ Entry a.stop (r.val+1) j t then
      LinearMap.proj ⟨⟨r.val, j⟩, Finset.mem_sigma.2 ⟨by simp, h.1⟩⟩ else 0

lemma coordMap_mem (K : Type) [Field K] {n : ℕ} (a : Presentation n) (v) :
    coordMap K a v ∈ homSpace K a := by
  refine ⟨fun r j t h => by simp [coordMap, h], fun r j t htj hjt hi ht => ?_⟩
  by_cases hb : j ∈ cells a.stop (r.val+1)
  · have hlow := (Finset.mem_Ico.1 hb).1
    simp at hlow
    have hp : (r.val : ℤ)+1 ≤ t := by
      by_contra! h
      have := a.mono (show t ≤ r.val by omega)
      omega
    have h₁ : Entry a.stop (r.val+1) j t := ⟨hp, by omega, htj, hjt⟩
    have h₂ : Entry a.stop (r.val+1) j (t+1) :=
      ⟨hi, ht, by omega, hjt.trans_le (a.mono (by omega))⟩
    simp only [coordMap, LinearMap.pi_apply, dif_pos (And.intro hb h₁), dif_pos (And.intro hb h₂)]
  · simp only [coordMap, LinearMap.pi_apply, hb, false_and, dif_neg, not_false_eq_true]

lemma sum_le_finrank (K : Type) [Field K] {n : ℕ} (a : Presentation n) :
    ∑ i ∈ Finset.Ico 0 (n:ℤ), width a.stop (i+1) ≤ Module.finrank K (homSpace K a) := by
  let S := Finset.Ico 0 (a.stop (a.stop n))
  have : Module.Finite K (homSpace K a) := Module.Finite.of_injective
    ({ toFun := fun x r (j t : S) => x.1 r j t, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
      homSpace K a →ₗ[K] Fin n → S → S → K) fun x y h => by
    ext r j t
    by_cases he : Entry a.stop (r.val+1) j t
    · obtain ⟨h1, h2, h3, h4⟩ := he
      have := r.isLt
      have := a.mono (show (r.val:ℤ)+1 ≤ n by omega)
      have := a.mono (show t ≤ a.stop n by omega)
      exact congrFun (congrFun (congrFun h r) ⟨j, Finset.mem_Ico.2 (by omega)⟩) ⟨t, Finset.mem_Ico.2 (by omega)⟩
    · rw [x.2.1 r j t he, y.2.1 r j t he]
  have inj : Injective ((coordMap K a).codRestrict (homSpace K a) (coordMap_mem K a)) := fun v w h => by
    funext ⟨⟨r, j⟩, hm⟩
    obtain ⟨hr, hj⟩ := Finset.mem_sigma.1 hm
    simp only [Finset.mem_Ico] at hr
    lift r to ℕ using hr.1
    have hb := Finset.mem_Ico.1 hj
    simp at hb
    have := a.positive (r+1)
    have he : Entry a.stop (r+1) j (a.stop (r+1)-1) := ⟨by omega, by omega, by omega, hb.2⟩
    simpa [coordMap, hj, he] using
      congrFun (congrFun (congrFun (congrArg Subtype.val h) ⟨r, by omega⟩) j) (a.stop (r+1)-1)
  simpa [Finset.card_sigma, width] using LinearMap.finrank_le_finrank_of_injective inj

lemma sum_period {M : Type*} [AddCommMonoid M] {n : ℕ} {g : ℤ → M} (h : Periodic g n) (s : ℤ) :
    ∑ i ∈ Finset.Ico s (s+n), g i = ∑ i ∈ Finset.Ico 0 (n:ℤ), g i := by
  have e := Int.image_Ico_emod s n (by omega)
  rw [← e, Finset.sum_image (Finset.card_image_iff.1 (by simp [e]))]
  exact Finset.sum_congr rfl fun i _ => by rw [Int.emod_def, mul_comm]; exact (h.sub_int_mul_eq _).symm

lemma width_periodic {n : ℕ} (a : Presentation n) :
    Periodic (fun i => width a.stop (i+1)) (n:ℤ) := fun t => by
  simp only [width, cells, Int.card_Ico, add_sub_cancel_right]
  rw [add_right_comm, a.periodic, a.periodic, add_sub_right_comm, a.periodic]
  omega

lemma strict {n : ℕ} (a : Presentation n) {s u v : ℤ} (hu : s ≤ u) (huv : u ≤ v)
    (h : a.stop u < a.stop v) :
    ∑ i ∈ Finset.Ico s u, width a.stop (i+1) < ∑ i ∈ Finset.Ico s v, width a.stop (i+1) := by
  induction v, huv using Int.leInduction with
  | base => omega
  | succ v huv ih =>
    rcases (a.mono huv).lt_or_eq with hh | hh
    · exact (ih hh).trans_le (Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right (by omega)))
    refine Finset.sum_lt_sum_of_subset (i := v) (Finset.Ico_subset_Ico_right (by omega))
      (Finset.mem_Ico.2 (by omega)) (by simp; omega) ?_ (by simp)
    have := a.positive (a.stop (v+1) - 1)
    simp only [width, cells, Int.card_Ico, add_sub_cancel_right]
    omega

def terminal (f : ℤ → ℤ) (p : ℤ × ℤ) : Prop := p.1 = p.2 ∨ p.2 = f p.1
def advance (f : ℤ → ℤ) (p : ℤ × ℤ) : ℤ × ℤ := (p.2, f p.1)

lemma keep (f : ℤ → ℤ) (k : ℕ) {p} (h : terminal f p) : terminal f ((advance f)^[k] p) :=
  Set.MapsTo.iterate (s := {p | terminal f p}) (fun _ h => (h.imp (congrArg f) id).symm) k h

lemma raw_iff (f : ℤ → ℤ) (k : ℕ) (p : ℤ × ℤ) :
    terminal f ((syzygy f)^[k] p) ↔ terminal f ((advance f)^[k] p) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply, iterate_succ_apply, ih, syzygy]
    split_ifs with h
    · exact iff_of_true (keep f k (Or.inl h)) (keep f (k+1) (Or.inl h))
    · rfl

lemma budget {n : ℕ} (a : Presentation n) {s : ℤ} (hs : a.stop s = s+1) (k : ℕ) (u v : ℤ)
    (hu : s ≤ u) (hun : u ≤ s+n) (huv : u ≤ v) (hv : v ≤ a.stop u)
    (hb : ∑ i ∈ Finset.Ico s (s+n), width a.stop (i+1) < ∑ i ∈ Finset.Ico s u, width a.stop (i+1) + k) :
    terminal a.stop ((advance a.stop)^[k] (u,v)) := by
  induction k generalizing u v with
  | zero =>
    have := Finset.sum_le_sum_of_subset (f := fun i => width a.stop (i+1)) (Finset.Ico_subset_Ico_right (a := s) hun)
    omega
  | succ k ih =>
    by_cases ht : terminal a.stop (u,v)
    · exact keep _ _ ht
    have hfv := a.mono huv
    rw [iterate_succ_apply]
    by_cases he : a.stop u = a.stop v
    · exact keep _ _ (Or.inr he)
    have := a.mono hun
    have := a.periodic s
    have := strict a hu huv (lt_of_le_of_ne hfv he)
    have : v ≠ a.stop u := fun h => ht (Or.inr h)
    exact ih v (a.stop u) (by omega) (by omega) hv hfv (by omega)

lemma two_mul_le {n : ℕ} (a : Presentation n) (hlen : ∀ i, i+2 ≤ a.stop i) :
    2*n ≤ ∑ i ∈ Finset.Ico 0 (n:ℤ), width a.stop (i+1) := by
  let Q (i : ℤ) : ℤ := a.stop i + (if a.stop i = a.stop (i-1) then 1 else 0) - i
  have per : Periodic (fun i => Q (i+1)) (n:ℤ) := fun t => by
    simp only [Q, add_sub_cancel_right]
    rw [add_right_comm, a.periodic, a.periodic]
    split_ifs <;> omega
  have row (i : ℤ) : 2 + Q (i+1+1) - Q (i+1) ≤ width a.stop (i+1) := by
    have := hlen (i+1)
    have := hlen (a.stop (i+1) - 1)
    have := a.mono (show i+1+1 ≤ a.stop (i+1)-1 by omega)
    have := a.mono (show i ≤ i+1 by omega)
    simp only [Q, width, cells, add_sub_cancel_right, Int.card_Ico]
    split_ifs <;> omega
  have h : ∑ i ∈ Finset.Ico 0 (n:ℤ), Q (i+1+1) = ∑ i ∈ Finset.Ico 0 (n:ℤ), Q (i+1) := by
    rw [Finset.sum_Ico_add' (fun i => Q (i+1)), zero_add, add_comm (n:ℤ)]
    exact sum_period per 1
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.Ico 0 (n:ℤ)) => row i
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, h, add_sub_cancel_right, ← Nat.cast_sum] at this
  simp [-Nat.cast_sum] at this
  omega

lemma stop_shift {n : ℕ} (a : Presentation n) (x q : ℤ) :
    a.stop (x + q*n) = a.stop x + q*n := by
  have h : Periodic (fun t => a.stop t - t) (n : ℤ) := fun t => by simp only [a.periodic]; omega
  have := h.int_mul q x
  dsimp at this
  omega

lemma eventual_period {α : Type*} [Fintype α] (g : α → α) (x : α) :
    g^[Fintype.card α] x ∈ periodicPts g := by
  obtain ⟨i, j, hne, h⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun t : Fin (Fintype.card α+1) => g^[t.val] x) (by simp)
  wlog hij : i.val < j.val generalizing i j
  · exact this j i hne.symm h.symm (by omega)
  have h₁ : IsPeriodicPt g (j.val-i.val) (g^[i.val] x) := by
    rw [IsPeriodicPt, IsFixedPt, ← iterate_add_apply, Nat.sub_add_cancel hij.le, ← h]
  have := h₁.apply_iterate (Fintype.card α-i.val)
  rw [← iterate_add_apply, Nat.sub_add_cancel (by omega)] at this
  exact mk_mem_periodicPts (by omega) this

lemma collapse {n : ℕ} [NeZero n] (a : Presentation n) (d : ℕ) {x y : ℤ}
    (h : a.stop^[d] (a.stop^[n] x) = a.stop^[d] (a.stop^[n] y)) : a.stop^[n] x = a.stop^[n] y := by
  let g (r : ZMod n) : ZMod n := a.stop r.val
  have sc : Semiconj (Int.cast : ℤ → ZMod n) a.stop g := fun x => by
    simp only [g, ZMod.val_intCast]
    rw [Int.emod_def, sub_eq_add_neg, ← mul_neg, mul_comm, stop_shift]
    simp
  have mem (x : ℤ) : (a.stop^[n] x : ZMod n) ∈ periodicPts g := by
    rw [(sc.iterate_right n).eq]
    simpa using eventual_period g x
  have he := ((bijOn_periodicPts g).iterate d).injOn (mem x) (mem y)
    (by simp only [← (sc.iterate_right d).eq, h])
  obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 he
  have hc (z : ℤ) : a.stop^[d] (z + q*n) = a.stop^[d] z + q*n :=
    (Commute.iterate_left (g := (· + q*n)) (fun z => stop_shift a z q) d).eq z
  rw [show a.stop^[n] y = a.stop^[n] x + q*n by rw [mul_comm]; omega, hc] at h
  linarith

theorem OMA.solution : OMA.R_mo_351323_R1.H1 := by
  intro K _ n hn a ⟨d, hd⟩ i
  have : NeZero n := ⟨hn.ne'⟩
  apply (raw_iff ..).2
  have dim := sum_le_finrank K a
  by_cases h : ∃ b : ℤ, a.stop b = b + 1
  · obtain ⟨b, hb⟩ := h
    have hs : a.stop (b+(i-1-b)/n*n) = b+(i-1-b)/n*n+1 := by rw [stop_shift, hb, add_right_comm]
    have := Int.emod_nonneg (i-1-b) (show (n:ℤ) ≠ 0 by omega)
    have := Int.emod_lt_of_pos (i-1-b) (show (0:ℤ) < n by omega)
    have := Int.ediv_mul_add_emod (i-1-b) n
    have := a.positive i
    have pos := strict a le_rfl (show b+(i-1-b)/n*n ≤ i by omega) (by omega)
    rw [Finset.Ico_self, Finset.sum_empty] at pos
    have := (sum_period (width_periodic a) (b+(i-1-b)/n*n)).trans_le dim
    exact budget a hs _ i (i+1) (by omega) (by omega) (by omega) (by omega) (by omega)
  · have h2 := (two_mul_le a fun j => by
      have := a.positive j
      have := not_exists.1 h j
      omega).trans dim
    have h0 : terminal a.stop ((advance a.stop)^[2*(d+n)] (i,i+1)) := by
      rw [show 2*(d+n) = (d+2*n) + d by omega, iterate_add_apply]
      exact keep _ _ ((raw_iff ..).1 (hd i))
    rw [← Nat.sub_add_cancel h2, iterate_add_apply]
    apply keep
    have two (m : ℕ) (p : ℤ × ℤ) : (advance a.stop)^[2*m] p = (a.stop^[m] p.1, a.stop^[m] p.2) := by
      rw [iterate_mul]
      exact congrFun (Prod.map_iterate a.stop a.stop m) p
    rw [two] at h0 ⊢
    simp only [terminal] at h0 ⊢
    rw [← iterate_succ_apply' a.stop, iterate_succ_apply] at h0 ⊢
    simp only [iterate_add_apply] at h0
    exact h0.imp (collapse a d) (collapse a d)
end
