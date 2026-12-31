import OMAStatements.S_oeis_a026796_c2
import Mathlib

namespace OMA.OEISA026796C2

open OMA.S_oeis_a026796_c2

open OMA.S_oeis_a026796_c2

def FF (s : Multiset ℕ) : Multiset ℕ :=
  (s.erase 3).map (fun d => d - 1) + Multiset.replicate (Multiset.card (s.erase 3)) 1

def GG (t : Multiset ℕ) : Multiset ℕ :=
  3 ::ₘ (t.filter (fun c => ¬ c = 1)).map (fun c => c + 1)

theorem sum_pred (e : Multiset ℕ) (h : ∀ x ∈ e, 1 ≤ x) :
    (e.map (fun d => d - 1)).sum + Multiset.card e = e.sum := by
  induction e using Multiset.induction_on with
  | empty => simp
  | cons x e ih =>
    have hx := h x (Multiset.mem_cons_self x e)
    have ih' := ih (fun y hy => h y (Multiset.mem_cons_of_mem hy))
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Multiset.sum_cons]
    omega

theorem sum_succ (e : Multiset ℕ) :
    (e.map (fun d => d + 1)).sum = e.sum + Multiset.card e := by
  induction e using Multiset.induction_on with
  | empty => simp
  | cons x e ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Multiset.sum_cons, ih]
    omega

theorem sum_rep (k : ℕ) : (Multiset.replicate k 1).sum = k := by simp

theorem FF_pos (s : Multiset ℕ) (hge : ∀ x ∈ s, 3 ≤ x) : ∀ i ∈ FF s, 0 < i := by
  intro i hi
  unfold FF at hi
  rw [Multiset.mem_add, Multiset.mem_map] at hi
  rcases hi with ⟨d, hd, hdi⟩ | hi
  · have hdi' : d - 1 = i := hdi
    have h := hge d (Multiset.mem_of_mem_erase hd)
    omega
  · have h := Multiset.eq_of_mem_replicate hi
    omega

theorem FF_sum (s : Multiset ℕ) (n : ℕ) (h3 : 3 ∈ s) (hge : ∀ x ∈ s, 3 ≤ x)
    (hs : s.sum = n + 3) : (FF s).sum = n := by
  unfold FF
  have h1 := sum_pred (s.erase 3) (fun x hx => by
    have h := hge x (Multiset.mem_of_mem_erase hx)
    omega)
  have h2 : (3 ::ₘ s.erase 3).sum = n + 3 := by
    rw [Multiset.cons_erase h3]
    exact hs
  rw [Multiset.sum_cons] at h2
  rw [Multiset.sum_add, sum_rep]
  omega

theorem FF_bal (s : Multiset ℕ) (hge : ∀ x ∈ s, 3 ≤ x) :
    2 * Multiset.count 1 (FF s) = Multiset.card (FF s) := by
  unfold FF
  have h0 : Multiset.count 1 ((s.erase 3).map (fun d => d - 1)) = 0 := by
    apply Multiset.count_eq_zero_of_notMem
    intro h
    obtain ⟨d, hd, hd1⟩ := Multiset.mem_map.mp h
    have hd1' : d - 1 = 1 := hd1
    have h' := hge d (Multiset.mem_of_mem_erase hd)
    omega
  rw [Multiset.count_add, h0, Multiset.count_replicate_self, Multiset.card_add, Multiset.card_map,
    Multiset.card_replicate]
  omega

theorem GF (s : Multiset ℕ) (h3 : 3 ∈ s) (hge : ∀ x ∈ s, 3 ≤ x) : GG (FF s) = s := by
  unfold GG FF
  have hE : ∀ x ∈ s.erase 3, 3 ≤ x := fun x hx => hge x (Multiset.mem_of_mem_erase hx)
  have h1 : Multiset.filter (fun c => ¬ c = 1) ((s.erase 3).map (fun d => d - 1))
      = (s.erase 3).map (fun d => d - 1) := by
    apply Multiset.filter_eq_self.mpr
    intro c hc
    obtain ⟨d, hd, hdc⟩ := Multiset.mem_map.mp hc
    have hdc' : d - 1 = c := hdc
    have h := hE d hd
    show ¬ c = 1
    omega
  have h2 : Multiset.filter (fun c => ¬ c = 1)
      (Multiset.replicate (Multiset.card (s.erase 3)) 1) = 0 := by
    apply Multiset.filter_eq_nil.mpr
    intro c hc hne
    exact hne (Multiset.eq_of_mem_replicate hc)
  rw [Multiset.filter_add, h1, h2, add_zero, Multiset.map_map]
  have h4 : Multiset.map ((fun c => c + 1) ∘ fun d => d - 1) (s.erase 3)
      = Multiset.map (fun x => x) (s.erase 3) := by
    apply Multiset.map_congr rfl
    intro x hx
    have h := hE x hx
    show x - 1 + 1 = x
    omega
  rw [h4, Multiset.map_id', Multiset.cons_erase h3]

theorem card_ne_one (t : Multiset ℕ) (bal : 2 * Multiset.count 1 t = Multiset.card t) :
    Multiset.card (t.filter (fun c => ¬ c = 1)) = Multiset.count 1 t := by
  have h1 : Multiset.count 1 t + Multiset.card (t.filter (fun c => ¬ c = 1))
      = Multiset.card t := by
    have h := congrArg Multiset.card (Multiset.filter_add_not (fun c => c = 1) t)
    rw [Multiset.card_add, Multiset.filter_eq', Multiset.card_replicate] at h
    exact h
  omega

theorem FG (t : Multiset ℕ) (bal : 2 * Multiset.count 1 t = Multiset.card t) :
    FF (GG t) = t := by
  unfold FF GG
  rw [Multiset.erase_cons_head, Multiset.map_map, Multiset.card_map, card_ne_one t bal]
  have h1 : Multiset.map ((fun d => d - 1) ∘ fun c => c + 1) (t.filter (fun c => ¬ c = 1))
      = Multiset.map (fun x => x) (t.filter (fun c => ¬ c = 1)) := by
    apply Multiset.map_congr rfl
    intro x _
    show x + 1 - 1 = x
    omega
  rw [h1, Multiset.map_id', ← Multiset.filter_eq', add_comm]
  exact Multiset.filter_add_not (fun c => c = 1) t

theorem GG_mem (t : Multiset ℕ) : 3 ∈ GG t := Multiset.mem_cons_self 3 _

theorem GG_pos (t : Multiset ℕ) : ∀ i ∈ GG t, 0 < i := by
  intro i hi
  unfold GG at hi
  rw [Multiset.mem_cons, Multiset.mem_map] at hi
  rcases hi with hi | ⟨c, _, hci⟩
  · omega
  · have hci' : c + 1 = i := hci
    omega

theorem GG_ge (t : Multiset ℕ) (pos : ∀ x ∈ t, 0 < x) : ∀ x ∈ GG t, 3 ≤ x := by
  intro i hi
  unfold GG at hi
  rw [Multiset.mem_cons, Multiset.mem_map] at hi
  rcases hi with hi | ⟨c, hc, hci⟩
  · omega
  · have hci' : c + 1 = i := hci
    have hc' := Multiset.mem_filter.mp hc
    have h1 := pos c hc'.1
    have h2 : ¬ c = 1 := hc'.2
    omega

theorem GG_sum (t : Multiset ℕ) (n : ℕ) (bal : 2 * Multiset.count 1 t = Multiset.card t)
    (hs : t.sum = n) : (GG t).sum = n + 3 := by
  unfold GG
  rw [Multiset.sum_cons, sum_succ, card_ne_one t bal]
  have h := congrArg Multiset.sum (Multiset.filter_add_not (fun c => c = 1) t)
  rw [Multiset.sum_add, Multiset.filter_eq', sum_rep] at h
  have h' : Multiset.count 1 t + (t.filter (fun c => ¬ c = 1)).sum = t.sum := h
  omega

theorem main' : 
    ∀ n : ℕ, a (n + 3) = b n
    := by
  intro n
  unfold a b
  apply Fintype.card_congr
  exact
    { toFun := fun p => ⟨⟨FF p.1.parts, fun {i} hi => FF_pos p.1.parts p.2.2 i hi,
          FF_sum p.1.parts n p.2.1 p.2.2 p.1.parts_sum⟩, FF_bal p.1.parts p.2.2⟩
      invFun := fun q => ⟨⟨GG q.1.parts, fun {i} hi => GG_pos q.1.parts i hi,
          GG_sum q.1.parts n q.2 q.1.parts_sum⟩,
          GG_mem q.1.parts, GG_ge q.1.parts (fun x hx => q.1.parts_pos hx)⟩
      left_inv := fun p => Subtype.ext (Nat.Partition.ext (GF p.1.parts p.2.1 p.2.2))
      right_inv := fun q => Subtype.ext (Nat.Partition.ext (FG q.1.parts q.2)) }

end OMA.OEISA026796C2

theorem OMA.solution : type_of% @OMA.S_oeis_a026796_c2.main := by
  exact OMA.OEISA026796C2.main'
