import OMAStatements.S_oeis_a293652

namespace OMA.R_oeis_a293652_R1

open OMA.S_oeis_a293652

theorem sum_gap {s : List ℕ} (h : ∀ x ∈ s, Nat.Prime x) :
    s.sum = 0 ∨ 2 ≤ s.sum := by
  cases s with
  | nil => exact .inl rfl
  | cons x xs =>
    have := (h x (by simp)).two_le
    rw [List.sum_cons]
    omega

theorem sum_prod {s : List ℕ} (h : ∀ x ∈ s, Nat.Prime x) : s.sum ≤ s.prod := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    have hx := (h x (by simp)).two_le
    have hs : ∀ y ∈ xs, Nat.Prime y := fun y hy => h y (by simp [hy])
    specialize ih hs
    rw [List.sum_cons, List.prod_cons]
    cases xs with
    | nil => simp
    | cons y ys =>
      have hy := (hs y (by simp)).two_le
      rw [List.sum_cons] at ih ⊢
      exact le_trans (by nlinarith [Nat.mul_le_mul_right x (show 2 ≤ y+ys.sum by omega), Nat.mul_le_mul_right (y+ys.sum) hx] : x+(y+ys.sum) ≤ x*(y+ys.sum)) (Nat.mul_le_mul_left _ ih)

theorem cut {s : List ℕ} {d k : ℕ} (hd : 0 < d) (hb : ∀ x ∈ s, x < d) (hk : k ≤ s.sum) :
    ∃ u v : List ℕ, s = u ++ v ∧ k ≤ u.sum ∧ u.sum < k+d := by
  induction s generalizing k with
  | nil =>
    rw [List.sum_nil] at hk
    exact ⟨[],[],rfl, hk, by simp; omega⟩
  | cons x xs ih =>
    have hx := hb x (by simp)
    rw [List.sum_cons] at hk
    by_cases he : k ≤ x
    · exact ⟨[x], xs, rfl, by simpa using he, by simp; omega⟩
    obtain ⟨u,v,h,h₁,h₂⟩ := ih (k := k-x) (fun y hy => hb y (by simp [hy])) (by omega)
    exact ⟨x::u,v,by rw [h]; rfl, by rw [List.sum_cons]; omega, by rw [List.sum_cons]; omega⟩

theorem even_cost {s : List ℕ} (hs : ∀ x ∈ s, Nat.Prime x) (he : s.sum % 2 = 0)
    (hl : 15 ≤ s.sum) : 3*(s.sum-3) ≤ s.prod := by
  have pair (a b : ℕ) (ha : 3 ≤ a) (hb : 3 ≤ b) : 3*(a+b-3) ≤ a*b := by
    have := Nat.sub_add_cancel (show 3 ≤ a+b by omega)
    nlinarith
  by_cases h : ∃ x ∈ s, 3 ≤ x
  · obtain ⟨x,hx,h3⟩ := h
    have hp := (hs x hx).eq_two_or_odd
    have hrest : ∀ y ∈ s.erase x, Nat.Prime y :=
      fun y hy => hs y (List.mem_of_mem_erase hy)
    have hv := sum_gap hrest
    have hperm := List.perm_cons_erase hx
    rw [hperm.sum_eq, List.sum_cons] at he ⊢
    rw [hperm.prod_eq, List.prod_cons]
    exact (pair _ _ h3 (by omega)).trans (Nat.mul_le_mul_left _ (sum_prod hrest))
  · push Not at h
    obtain ⟨u,v,rfl,ha,hb⟩ := cut (k := 3) (by decide : 0 < 3) h (by omega)
    rw [List.sum_append] at hl ⊢
    rw [List.prod_append]
    simp only [List.forall_mem_append] at hs
    exact (pair _ _ ha (by omega)).trans (Nat.mul_le_mul (sum_prod hs.1) (sum_prod hs.2))

theorem three_groups {s : List ℕ} {d : ℕ} (hs : ∀ x ∈ s, Nat.Prime x)
    (hd : 15 ≤ d) (hp : 5*d ≤ s.sum) (h : ∀ x ∈ s, x < d) :
    (s.sum-d)*(3*(d-3)) ≤ s.prod := by
  obtain ⟨u,v,rfl,hu,hv⟩ := cut (k := d) (by omega) h (by omega)
  rw [List.sum_append] at hp ⊢
  simp only [List.forall_mem_append] at h hs
  obtain ⟨a,b,rfl,ha,hb⟩ := cut (k := d) (by omega) h.2 (by omega)
  rw [List.sum_append] at hp ⊢
  rw [List.prod_append, List.prod_append]
  simp only [List.forall_mem_append] at hs
  have hle : u.sum+(a.sum+b.sum)-d ≤ 5*b.sum := by omega
  calc
    _ ≤ (5*b.sum)*(3*d) := Nat.mul_le_mul hle (by omega)
    _ = 15*(d*b.sum) := by ring
    _ ≤ u.prod*(a.prod*b.prod) := Nat.mul_le_mul (by have := sum_prod hs.1; omega)
      (Nat.mul_le_mul (ha.trans (sum_prod hs.2.1)) (sum_prod hs.2.2))

theorem lower {p m q d : ℕ} (hp : p.Prime) (hm : IsLeastComposite p m)
    (hq : q ∈ m.primeFactors) (hmax : ∀ x ∈ m.primeFactors, x ≤ q)
    (hd : 15 ≤ d) (hpd : 5*d ≤ p) (hlt : q ≤ p-d) :
    (p-d)*(3*(d-3)) ≤ m := by
  obtain ⟨h1,_,hsum⟩ := hm.1
  have hs := @Nat.prime_of_mem_primeFactorsList m
  have hprod := Nat.prod_primeFactorsList (n := m) (by omega)
  by_cases he : q < d
  · have e := three_groups (s := m.primeFactorsList) (d := d) (fun x hx => hs hx) hd
      (by omega) (fun x hx => lt_of_le_of_lt (hmax x (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hx)) he)
    rwa [hsum,hprod] at e
  have hmem := Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hq
  have hqo := (Nat.prime_of_mem_primeFactorsList hmem).eq_two_or_odd
  have hpo := hp.eq_two_or_odd
  have hperm := List.perm_cons_erase hmem
  rw [hperm.sum_eq,List.sum_cons] at hsum
  rw [hperm.prod_eq,List.prod_cons] at hprod
  let s := m.primeFactorsList.erase q
  have hsum' : q + s.sum = p := hsum
  have hc := even_cost (s := s) (fun _ hy => Nat.prime_of_mem_primeFactorsList
    (List.mem_of_mem_erase hy)) (by omega) (by omega)
  rw [← hprod]
  refine le_trans ?_ (Nat.mul_le_mul_left q hc)
  have e : s.sum-3 = (d-3)+(p-d-q) := by omega
  rw [e, Nat.mul_add, Nat.mul_add]
  have z : (p-d)*(3*(d-3)) = q*(3*(d-3))+(p-d-q)*(3*(d-3)) := by
    rw [← Nat.add_mul, show q + (p-d-q) = p-d by omega]
  rw [z]
  apply Nat.add_le_add_left
  rw [show q*(3*(p-d-q)) = (p-d-q)*(3*q) by ring]
  exact Nat.mul_le_mul_left _ (by omega)

theorem conclusion {p m d w r : ℕ} (hp : p.Prime) (hm : IsLeastComposite p m)
    (ht : 22 < primeType p m) (hd : 15 ≤ d) (hpd : 5*d ≤ p)
    (hc : Nat.count Nat.Prime p ≤ Nat.count Nat.Prime (p-d) + 22)
    (hw : 2 ≤ w) (hr : r.Prime) (hs : w.primeFactorsList.sum + r = p)
    (hb : p*w < (p-d)*(3*(d-3))) : False := by
  have hr2 := hr.two_le
  have h1 := hm.1.1
  have hn : m.primeFactors.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    simp only [Ne, Nat.primeFactors_eq_empty]
    omega
  obtain ⟨q,hq,he⟩ := Finset.exists_mem_eq_sup m.primeFactors hn id
  change m.primeFactors.sup id = q at he
  unfold primeType at ht
  rw [he] at ht
  have lq : q < p-d := Nat.lt_of_count_lt_count (p := Nat.Prime) (by omega)
  have hl := lower hp hm hq (fun x hx => he ▸ (Finset.le_sup (f := id) hx)) hd hpd lq.le
  have hwr : m ≤ w*r := by
    apply hm.2
    refine ⟨by nlinarith, Nat.not_prime_mul (by omega) hr.ne_one, ?_⟩
    rw [(Nat.perm_primeFactorsList_mul (by omega : w ≠ 0) hr.ne_zero).sum_eq,
      List.sum_append, Nat.primeFactorsList_prime hr, List.sum_singleton, hs]
  have e := Nat.mul_le_mul_right w (show r ≤ p by omega)
  rw [mul_comm r] at e
  omega

def H1 : Prop :=
  ∀ p : ℕ, 83 ≤ p → p < 4922789940 → p.Prime →
    ∃ d w r : ℕ, 15 ≤ d ∧ 5*d ≤ p ∧ Nat.count Nat.Prime p ≤ Nat.count Nat.Prime (p-d) + 22 ∧
      2 ≤ w ∧ r.Prime ∧ w.primeFactorsList.sum + r = p ∧ p*w < (p-d)*(3*(d-3))

def H2 : Prop :=
  ∀ p : ℕ, 4922789940 ≤ p → p < 8351358780 → p.Prime →
    ∃ d w r : ℕ, 15 ≤ d ∧ 5*d ≤ p ∧ Nat.count Nat.Prime p ≤ Nat.count Nat.Prime (p-d) + 22 ∧
      2 ≤ w ∧ r.Prime ∧ w.primeFactorsList.sum + r = p ∧ p*w < (p-d)*(3*(d-3))

def H3 : Prop :=
  ∀ p : ℕ, 8351358780 ≤ p → p < 11315969910 → p.Prime →
    ∃ d w r : ℕ, 15 ≤ d ∧ 5*d ≤ p ∧ Nat.count Nat.Prime p ≤ Nat.count Nat.Prime (p-d) + 22 ∧
      2 ≤ w ∧ r.Prime ∧ w.primeFactorsList.sum + r = p ∧ p*w < (p-d)*(3*(d-3))

def H4 : Prop :=
  ∀ p : ℕ, 11315969910 ≤ p → p < 14000000010 → p.Prime →
    ∃ d w r : ℕ, 15 ≤ d ∧ 5*d ≤ p ∧ Nat.count Nat.Prime p ≤ Nat.count Nat.Prime (p-d) + 22 ∧
      2 ≤ w ∧ r.Prime ∧ w.primeFactorsList.sum + r = p ∧ p*w < (p-d)*(3*(d-3))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a293652.main := by
  intro a1 a2 a3 a4
  intro p m hp _ hm ht
  by_contra! he
  have hl : 83 ≤ p := by
    by_contra! h
    have e : Nat.count Nat.Prime 83 = 22 := by decide +kernel
    have := Nat.count_monotone Nat.Prime h.le
    unfold primeType at ht
    omega
  by_cases e1 : p < 4922789940
  · obtain ⟨d,w,r,hd,hp₁,hc,hw,hr,hs,hb⟩ := a1 p (by omega) (by omega) hp
    exact conclusion hp hm ht hd hp₁ hc hw hr hs hb
  by_cases e2 : p < 8351358780
  · obtain ⟨d,w,r,hd,hp₁,hc,hw,hr,hs,hb⟩ := a2 p (by omega) (by omega) hp
    exact conclusion hp hm ht hd hp₁ hc hw hr hs hb
  by_cases e3 : p < 11315969910
  · obtain ⟨d,w,r,hd,hp₁,hc,hw,hr,hs,hb⟩ := a3 p (by omega) (by omega) hp
    exact conclusion hp hm ht hd hp₁ hc hw hr hs hb
  obtain ⟨d,w,r,hd,hp₁,hc,hw,hr,hs,hb⟩ := a4 p (by omega) (by omega) hp
  exact conclusion hp hm ht hd hp₁ hc hw hr hs hb

end OMA.R_oeis_a293652_R1
