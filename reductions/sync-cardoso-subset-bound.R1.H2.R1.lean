import OMAReductions.R_sync_cardoso_subset_bound_R1
import Mathlib

-- Credit: @Qwert-ly

namespace OMA.R_sync_cardoso_subset_bound_R1_H2_R1

open OMA.S_sync_cardoso_subset_bound

private def T (x : ℕ) := x * (x + 1) / 2
private def B (n s : ℕ) := (n - 1)^2 -
  ceilDiv (n - s) s * (2*n - s * ceilDiv n s - 1)
private def D (n s : ℕ) := if s ≤ 1 then 0 else if 2*s ≤ n then B n s
  else (2*s-1)*(2*s-2) - T (2*s-n)
private def L (n : ℕ) := 2*n*(n-1)-1

private lemma twice (x : ℕ) : 2*T x = x*(x+1) := by
  unfold T
  have h : ∃ a, x*(x+1) = a+a := by
    rcases show x = 2*(x/2) ∨ x = 2*(x/2)+1 by omega with h | h
    · exact ⟨x/2*(x+1), by nlinarith⟩
    · exact ⟨x*(x/2+1), by nlinarith⟩
  obtain ⟨a,ha⟩ := h
  omega

private lemma tri_step (x : ℕ) : T (x+1) = T x + (x+1) := by
  nlinarith [twice x, twice (x+1)]

private lemma tri_mono : Monotone T := monotone_nat_of_le_succ fun i => by
  rw [tri_step]; omega

private lemma tri_ge (x : ℕ) : x ≤ T x := by
  cases x with
  | zero => omega
  | succ i => rw [tri_step]; omega

private lemma bounds {n s : ℕ} (hs : 1 ≤ s) (hn : s ≤ n) :
    s*((n-1)/s) < n ∧ n ≤ s*((n-1)/s+1) := by
  have := Nat.div_add_mod (n-1) s
  have := Nat.mod_lt (n-1) hs
  rw [Nat.mul_add, Nat.mul_one]
  omega

private lemma budget {n s : ℕ} (hs : 1 ≤ s) (hn : s ≤ n) :
    B n s + ceilDiv (n-s) s * (2*n - s * ceilDiv n s - 1) = (n-1)^2 ∧
    B n s + ((n-1)/s)*(2*n) = (n-1)^2 + ((n-1)/s)*(s*((n-1)/s+1)+1) := by
  have h₁ : ceilDiv (n-s) s = (n-1)/s := by unfold ceilDiv; rw [Nat.sub_add_cancel hn]
  have h₂ : ceilDiv n s = (n-1)/s+1 := by
    unfold ceilDiv
    rw [show n+s-1 = n-1+s by omega, Nat.add_div_right _ hs]
  obtain ⟨ha,hb⟩ := bounds hs hn
  have hc : s*((n-1)/s+1)+1 ≤ 2*n := by rw [Nat.mul_add, Nat.mul_one]; omega
  have hd : (n-1)/s * (2*n - s*((n-1)/s+1) - 1) ≤ (n-1)^2 := by
    rw [sq]
    exact Nat.mul_le_mul (Nat.div_le_self _ _) (by omega)
  constructor
  · unfold B
    rw [h₁, h₂, Nat.sub_add_cancel hd]
  · unfold B
    rw [h₁, h₂]
    have he := Nat.sub_add_cancel hd
    have hf := congrArg ((n-1)/s * ·) (Nat.sub_add_cancel hc)
    rw [Nat.mul_add] at hf
    rw [Nat.sub_sub] at he ⊢
    omega

-- The correction is maximal at the Euclidean quotient.
private lemma compareB {n s : ℕ} (hs : 1 ≤ s) (hn : s ≤ n) (j : ℕ) :
    B n s + j*(2*n) ≤ (n-1)^2 + j*(s*(j+1)+1) := by
  have h := (budget hs hn).2
  obtain ⟨ha,hb⟩ := bounds hs hn
  let q := (n-1)/s
  change B n s + q*(2*n) = (n-1)^2 + q*(s*(q+1)+1) at h
  rcases lt_trichotomy j q with hj | hj | hj
  · have hu : s*(j+q+1)+1 ≤ 2*n := by
      nlinarith [Nat.mul_le_mul_left s (show j+1 ≤ q from hj), show s*q < n from ha]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj.le
    rw [hd] at h hu
    nlinarith only [h, Nat.mul_le_mul_left d hu]
  · subst j; exact h.le
  · have hu : 2*n ≤ s*(j+q+1)+1 := by
      nlinarith [Nat.mul_le_mul_left s (show q+1 ≤ j from hj), show n ≤ s*(q+1) from hb]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj.le
    nlinarith only [h, Nat.mul_le_mul_left d hu]

private lemma monoB {n a s : ℕ} (ha : 1 ≤ a) (h : a ≤ s) (hn : s ≤ n) :
    B n a ≤ B n s := by
  have hc := compareB ha (h.trans hn) ((n-1)/s)
  have hb := (budget (ha.trans h) hn).2
  have := Nat.mul_le_mul_left ((n-1)/s) (Nat.add_le_add_right
    (Nat.mul_le_mul_right ((n-1)/s+1) h) 1)
  omega

private lemma low {n s : ℕ} (hs : 2 ≤ s) (h : 2*s ≤ n) : D n s = B n s := by
  simp [D, show ¬ s ≤ 1 by omega, h]

private lemma boundary {s : ℕ} (hs : 2 ≤ s) :
    D (2*s) s = (2*s-1)*(2*s-2) := by
  rw [low hs le_rfl]
  have h := (budget (n := 2*s) (s := s) (by omega) (by omega)).2
  rw [show (2*s-1)/s = 1 from Nat.div_eq_of_lt_le (by omega) (by omega)] at h
  zify [show 1 ≤ 2*s by omega, show 2 ≤ 2*s by omega] at h ⊢
  linarith

private lemma high {n s : ℕ} (hs : 2 ≤ s) (hn : s ≤ n) (hh : n ≤ 2*s) :
    D n s + T (2*s-n) = (2*s-1)*(2*s-2) := by
  rcases hh.eq_or_lt with e | e
  · subst n; rw [boundary hs]; simp [T]
  simp only [D, if_neg (show ¬ s ≤ 1 by omega), if_neg (show ¬ 2*s ≤ n by omega)]
  apply Nat.sub_add_cancel
  have h := tri_mono (show 2*s-n ≤ s by omega)
  have ht := twice s
  suffices s ≤ 2*s-2 ∧ s+1 ≤ 2*s-1 by
    nlinarith [Nat.mul_le_mul this.2 this.1]
  omega

private lemma poly {n s : ℕ} (hs : 2 ≤ s) (hn : s ≤ n) (hh : n ≤ 2*s) :
    2*D n s + n^2 + 14*s = 4*s^2 + 4*s*n + n + 4 := by
  have h := high hs hn hh
  have t := twice (2*s-n)
  zify [hh, show 1 ≤ 2*s by omega, show 2 ≤ 2*s by omega] at h t ⊢
  linarith

private lemma large {n s : ℕ} (hs : 2 ≤ s) (hn : s ≤ n) (hh : n < 2*s) :
    n*(n-1) ≤ D n s + 1 ∧ (n-1)^2 ≤ D n s := by
  have h := poly hs hn hh.le
  have a := Nat.mul_le_mul (show n+1 ≤ 2*s from hh) (show n+1 ≤ 2*s from hh)
  have b := Nat.mul_le_mul_right (2*n-7) (show n+1 ≤ 2*s from hh)
  by_cases small : n ≤ 3
  · have : 2 ≤ n := by omega
    interval_cases n <;> interval_cases s <;> norm_num [D,T] at *
  zify [show 7 ≤ 2*n by omega, show 1 ≤ n by omega] at h a b ⊢
  constructor <;> linarith

private lemma monoD {n a s : ℕ} (ha : a ≤ s) (hn : s ≤ n) : D n a ≤ D n s := by
  by_cases h : a ≤ 1
  · simp [D, h]
  by_cases u : 2*s ≤ n
  · rw [low (by omega) u, low (by omega) (by omega)]
    exact monoB (by omega) ha hn
  by_cases v : 2*a ≤ n
  · rw [low (by omega) v]
    exact (Nat.sub_le _ _).trans (large (by omega) hn (by omega)).2
  have h₁ := poly (by omega : 2 ≤ a) (by omega : a ≤ n) (by omega)
  have h₂ := poly (by omega : 2 ≤ s) hn (by omega)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ha
  nlinarith only [h₁,h₂, Nat.mul_le_mul_left d (show 14 ≤ 4*(a+(a+d)+n) by omega)]

private lemma pairD {n : ℕ} (hn : 4 ≤ n) : D n 2 = T (n-1) := by
  rw [low (by decide) (by omega)]
  have h₁ := (budget (n := n) (s := 2) (by decide) (by omega)).2
  have h₂ := twice (n-1)
  rcases show n-1 = 2*((n-1)/2) ∨ n-1 = 2*((n-1)/2)+1 by omega with e | e <;>
    have f : n = n-1+1 := by omega
  all_goals
    generalize (n-1)/2 = q at *
    rw [e] at h₁ h₂ f
    rw [e, f]
    rw [f] at h₁
    linarith

private lemma pair_le {n : ℕ} (hn : 2 ≤ n) : T (n-1) ≤ D n 2 := by
  by_cases h : 4 ≤ n
  · exact (pairD h).ge
  interval_cases n <;> norm_num [D,T]

private lemma growLow {x a : ℕ} (ha : 2 ≤ a) (hx : 2*a ≤ x) :
    D x a + x ≤ D (x+1) a := by
  by_cases h : a = 2
  · subst a
    rw [pairD (by omega), pairD (by omega), Nat.add_sub_cancel]
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ x)] using (tri_step (x-1)).ge
  rw [low ha hx, low ha (by omega)]
  have hb := (budget (s := a) (n := x+1) (by omega) (by omega)).2
  rw [Nat.add_sub_cancel] at hb
  have hc := compareB (s := a) (n := x) (by omega) (by omega) (x/a)
  have hd : 2*(x/a)+1 ≤ x := by
    have := (bounds (n := x+1) (s := a) (by omega) (by omega)).1
    rw [Nat.add_sub_cancel] at this
    have := Nat.mul_le_mul_right (x/a) (show 3 ≤ a by omega)
    omega
  zify [show 1 ≤ x by omega] at hb hc hd ⊢
  linarith

private lemma grow {a m n : ℕ} (ha : 2 ≤ a) (hm : a ≤ m) (hn : m ≤ n) :
    D m a + T (n-m) ≤ D n a := by
  induction n, hn using Nat.le_induction with
  | base => simp [T]
  | succ n hn ih =>
    by_cases h : 2*a ≤ n
    · have := growLow ha h
      rw [show n+1-m = n-m+1 by omega, tri_step]
      omega
    have u := high ha hm (by omega)
    have v := high ha (n := n+1) (by omega) (by omega)
    have w := twice (2*a-m)
    have r := twice (n+1-m)
    have t := twice (2*a-(n+1))
    have eq : 2*a-m = (n+1-m)+(2*a-(n+1)) := by omega
    generalize 2*a-m = i, n+1-m = j, 2*a-(n+1) = l at *
    rw [eq] at w u
    nlinarith only [w,u,v,r,t,Nat.zero_le (j*l)]

variable {n k m : ℕ} {δ : Aut n k}

private def Merge (δ : Aut n k) (S : Finset (Fin n)) (d : ℕ) :=
  ∃ w : List (Fin k), w.length ≤ d ∧ ∃ q, ∀ p ∈ S, act δ w p = q

private lemma weaken {S : Finset (Fin n)} {a b : ℕ} (h : Merge δ S a) (e : a ≤ b) :
    Merge δ S b := by
  obtain ⟨w,hw,hq⟩ := h
  exact ⟨w,hw.trans e,hq⟩

private lemma size (S : Finset (Fin n)) : S.card ≤ n := by
  simpa using Finset.card_le_univ S

private lemma join (δ : Aut n k) (u v : List (Fin k)) (p : Fin n) :
    act δ (u ++ v) p = act δ v (act δ u p) := List.foldl_append

private lemma chain {S : Finset (Fin n)} (w : List (Fin k)) {a b : ℕ}
    (h : Merge δ (S.image (act δ w)) a) (e : w.length + a ≤ b) : Merge δ S b := by
  obtain ⟨v,hv,q,hq⟩ := h
  refine ⟨w ++ v, by rw [List.length_append]; omega, q, fun p hp => ?_⟩
  rw [join]
  exact hq _ (Finset.mem_image_of_mem _ hp)

private lemma drop {S : Finset (Fin n)} {x y : Fin n} (hx : x ∈ S) (hy : y ∈ S)
    (hne : x ≠ y) {f : Fin n → Fin n} (he : f x = f y) :
    (S.image f).card < S.card :=
  lt_of_le_of_ne Finset.card_image_le fun h => hne (Finset.card_image_iff.mp h hx hy he)

private lemma smallSet {S : Finset (Fin n)} (hn : 0 < n) (hs : S.card ≤ 1) :
    ∃ q, ∀ p ∈ S, p = q := by
  rcases S.eq_empty_or_nonempty with e | ⟨q,hq⟩
  · exact ⟨⟨0,hn⟩, by simp [e]⟩
  exact ⟨q, fun _ hp => Finset.card_le_one.mp hs _ hp _ hq⟩

private lemma edge (hr : ∃ w, Reset δ w) (F : Finset (Finset (Fin n)))
    (hF : F.Nonempty) (hc : ∀ S ∈ F, S.card = 2) :
    ∃ S ∈ F, ∃ a, S.image (fun x => δ x a) ∉ F := by
  by_contra! h
  obtain ⟨w,q,hq⟩ := hr
  obtain ⟨S,hS⟩ := hF
  have stay : ∀ v : List (Fin k), ∀ P ∈ F, P.image (act δ v) ∈ F := by
    intro v
    induction v with
    | nil => intro P hp; change P.image id ∈ F; simpa using hp
    | cons a v ih =>
      intro P hp
      rw [← show (act δ v) ∘ (fun x => δ x a) = act δ (a::v) from rfl, ← Finset.image_image]
      exact ih _ (h P hp a)
  have hle : S.image (act δ w) ⊆ {q} := by
    intro x hx
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_singleton.mpr (hq p)
  have := Finset.card_le_card hle
  rw [hc _ (stay w S hS), Finset.card_singleton] at this
  omega

-- Grow a family of solved pairs, charging at most one new letter per pair.
private lemma pairs (hr : ∃ w, Reset δ w) (hn : 2 ≤ n) :
    ∃ A : Finset (Fin k), A.card ≤ T (n-1) ∧
      ∀ S : Finset (Fin n), S.card ≤ 2 →
        ∃ w : List (Fin k), (∀ a ∈ w, a ∈ A) ∧ w.length ≤ T (n-1) ∧
          ∃ q, ∀ p ∈ S, act δ w p = q := by
  let P := (Finset.univ : Finset (Fin n)).powersetCard 2
  have cp : P.card = T (n-1) := by
    simp [P, Finset.card_powersetCard, Nat.choose_two_right, T,
      Nat.sub_add_cancel (show 1 ≤ n by omega), Nat.mul_comm]
  suffices aux : ∀ i : ℕ, i ≤ P.card →
      ∃ (A : Finset (Fin k)) (F : Finset (Finset (Fin n))),
        A.card ≤ i ∧ F ⊆ P ∧ F.card+i = P.card ∧
        ∀ S : Finset (Fin n), S.card ≤ 2 → S ∉ F →
          ∃ w : List (Fin k), (∀ a ∈ w, a ∈ A) ∧ w.length ≤ i ∧
            ∃ q, ∀ p ∈ S, act δ w p = q by
    obtain ⟨A,F,ha,_,hf,h⟩ := aux P.card le_rfl
    have e : F = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [← cp]
    exact ⟨A,ha,fun S hs => h S hs (by simp [e])⟩
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨∅, P, by simp, le_rfl, rfl, fun S hs he => ⟨[], by simp, le_rfl, ?_⟩⟩
    have hne : S.card ≠ 2 := fun h => he (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,h⟩)
    exact smallSet (by omega) (by omega)
  | succ i ih =>
    intro hi
    obtain ⟨A,F,ha,hp,hf,h⟩ := ih (by omega)
    obtain ⟨S,hs,a,he⟩ := edge hr F (Finset.card_pos.mp (by omega))
      (fun R hR => (Finset.mem_powersetCard.mp (hp hR)).2)
    refine ⟨insert a A, F.erase S, (Finset.card_insert_le _ _).trans (by omega),
      (Finset.erase_subset _ _).trans hp, by rw [Finset.card_erase_of_mem hs]; omega, ?_⟩
    intro R hR hr'
    by_cases e : R = S
    · subst R
      obtain ⟨w,hw,hl,hq⟩ := h _ (Finset.card_image_le.trans hR) he
      refine ⟨a::w, ?_, by simp; omega, ?_⟩
      · intro b hb
        exact Finset.mem_insert.mpr ((List.mem_cons.mp hb).imp_right (hw b))
      obtain ⟨q,hq⟩ := hq
      exact ⟨q,fun p hsp => hq _ (Finset.mem_image_of_mem _ hsp)⟩
    obtain ⟨w,hw,hl,hq⟩ := h R hR (fun hh => hr' (Finset.mem_erase.mpr ⟨e,hh⟩))
    exact ⟨w,fun b hb => Finset.mem_insert_of_mem (hw b hb),by omega,hq⟩

private lemma fromPairs (hn : 2 ≤ n) (A : Finset (Fin k))
    (h : ∀ S : Finset (Fin n), S.card ≤ 2 →
      ∃ w : List (Fin k), (∀ a ∈ w, a ∈ A) ∧ w.length ≤ T (n-1) ∧
        ∃ q, ∀ p ∈ S, act δ w p = q) :
    ∃ w : List (Fin k), (∀ a ∈ w, a ∈ A) ∧ Reset δ w := by
  suffices aux : ∀ S : Finset (Fin n), ∃ w : List (Fin k), (∀ a ∈ w, a ∈ A) ∧
      ∃ q, ∀ p ∈ S, act δ w p = q by
    obtain ⟨w,hw,q,hq⟩ := aux Finset.univ
    exact ⟨w,hw,q,fun p => hq p (Finset.mem_univ _)⟩
  intro S
  -- The image need only have smaller cardinality.
  suffices aux : ∀ i, ∀ R : Finset (Fin n), R.card ≤ i →
      ∃ w : List (Fin k), (∀ a ∈ w, a ∈ A) ∧
        ∃ q, ∀ p ∈ R, act δ w p = q from aux _ S le_rfl
  intro i
  induction i with
  | zero =>
    intro R hr
    exact ⟨[],by simp,smallSet (by omega) (by omega)⟩
  | succ i ih =>
    intro R hr
    by_cases hs : R.card ≤ 1
    · exact ⟨[],by simp,smallSet (by omega) hs⟩
    obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp (by omega : 1 < R.card)
    obtain ⟨u,hu,_,z,hz⟩ := h {x,y} (by
      exact (Finset.card_insert_le _ _).trans (by simp))
    have hd := drop hx hy hne ((hz x (by simp)).trans (hz y (by simp)).symm)
    obtain ⟨v,hv,q,hq⟩ := ih (R.image (act δ u)) (by omega)
    refine ⟨u ++ v,fun a ha => (List.mem_append.mp ha).elim (hu a) (hv a),q,fun p hp => ?_⟩
    rw [join]
    exact hq _ (Finset.mem_image_of_mem _ hp)

private lemma liftWord {j : ℕ} (f : Fin j → Fin k) (w : List (Fin j)) (p : Fin n) :
    act δ (w.map f) p = act (fun x a => δ x (f a)) w p := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih => exact ih _

private lemma letters (hr : ∃ w, Reset δ w) (hn : 2 ≤ n)
    (hmin : ∀ j < k, ∀ f : Fin j → Fin k, ¬ ∃ w, Reset (fun x a => δ x (f a)) w) :
    k ≤ T (n-1) := by
  obtain ⟨A,ha,h⟩ := pairs hr hn
  by_contra! e
  obtain ⟨w,hw,q,hq⟩ := fromPairs hn A h
  let g := (Fintype.equivFinOfCardEq (show Fintype.card A = A.card by simp)).symm
  let f : Fin A.card → Fin k := fun i => (g i).val
  have lift : ∃ v, List.map f v = w := by
    clear hq
    induction w with
    | nil => exact ⟨[],rfl⟩
    | cons a w ih =>
      obtain ⟨v,hv⟩ := ih (fun b hb => hw b (by simp [hb]))
      refine ⟨g.symm ⟨a, hw a (by simp)⟩ :: v, ?_⟩
      simp [hv,f]
  obtain ⟨v,rfl⟩ := lift
  exact hmin _ (by omega) f ⟨v,q,fun p => (liftWord f v p).symm.trans (hq p)⟩

private lemma transport {γ : Aut m k} (f : Fin n → Fin m)
    (hf : ∀ p a, f (δ p a) = γ (f p) a) (w : List (Fin k)) (p : Fin n) :
    f (act δ w p) = act γ w (f p) := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih =>
    change f (act δ w (δ p a)) = act γ w (γ (f p) a)
    rw [ih, hf]

private def SC (δ : Aut n k) := ∀ x y, ∃ w, act δ w x = y

-- Expand the destination backwards until it meets an occupied state.
private lemma path (G R : Finset (Fin n)) (hr : R.Nonempty)
    (hdis : Disjoint R G) (ha : ∀ x, ∃ w, act δ w x ∈ G) :
    ∃ w : List (Fin k), w.length + R.card + G.card ≤ n + 1 ∧ ∃ x ∈ R, act δ w x ∈ G := by
  suffices aux : ∀ i : ℕ, ∀ F : Finset (Fin n), F.card + i = n →
      R.card + F.card ≤ n+1 → G ⊆ F → (∀ p ∈ F, ∃ w : List (Fin k), w.length + G.card ≤ F.card ∧ act δ w p ∈ G) →
      ∃ w : List (Fin k), w.length + R.card + G.card ≤ n + 1 ∧ ∃ x ∈ R, act δ w x ∈ G by
    exact aux (n-G.card) G (by have := size G; omega) (by
      have := size (R ∪ G)
      rw [Finset.card_union_of_disjoint hdis] at this
      omega) (fun _ h => h)
      (fun p hp => ⟨[],by simp,hp⟩)
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro F hf gap hg hp
    by_cases hit : ∃ x ∈ R, x ∈ F
    · obtain ⟨x,hx,hf'⟩ := hit
      obtain ⟨w,hw,hw'⟩ := hp x hf'
      have : R.card + F.card ≤ n + 1 := by
        exact gap
      exact ⟨w,by omega,x,hx,hw'⟩
    have edge' : ∃ x ∉ F, ∃ a, δ x a ∈ F := by
      by_contra! h
      obtain ⟨p,hp'⟩ := hr
      obtain ⟨w,hw⟩ := ha p
      have stay : ∀ v : List (Fin k), ∀ y ∉ F, act δ v y ∉ F := by
        intro v
        induction v with
        | nil => exact fun _ h' => h'
        | cons a v ih' => exact fun y hy => ih' _ (h y hy a)
      exact stay w p (fun h' => hit ⟨p,hp',h'⟩) (hg hw)
    obtain ⟨x,hx,a,he⟩ := edge'
    have hc := Finset.card_insert_of_notMem hx
    have := size (insert x F)
    have hh := size (R ∪ F)
    rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr (fun x h₁ h₂ =>
      hit ⟨x,h₁,h₂⟩))] at hh
    refine ih (i-1) (by omega) (insert x F) (by omega) (by omega)
      (fun y hy => Finset.mem_insert_of_mem (hg hy)) ?_
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | h
    · obtain ⟨w,hw,hg'⟩ := hp _ he
      exact ⟨a::w,by rw [List.length_cons]; omega,hg'⟩
    obtain ⟨w,hw,hg'⟩ := hp _ h
    exact ⟨w,by omega,hg'⟩

private lemma sinkWord (G : Finset (Fin n)) (ha : ∀ x, ∃ w, act δ w x ∈ G)
    (hc : ∀ x ∈ G, ∀ w, act δ w x ∈ G) (S : Finset (Fin n)) :
    ∃ w : List (Fin k), w.length + T (n-G.card-(S \ G).card) ≤ T (n-G.card) ∧
      ∀ p ∈ S, act δ w p ∈ G := by
  induction h : (S \ G).card using Nat.strong_induction_on generalizing S with
  | h j ih =>
    by_cases h0 : j = 0
    · refine ⟨[], by simp [h0], fun p hp => ?_⟩
      exact Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (h.trans h0)) hp
    obtain ⟨u,hu,x,hx,he⟩ := path G (S \ G) (Finset.card_pos.mp (by omega))
      (Finset.disjoint_left.mpr fun _ h' => (Finset.mem_sdiff.mp h').2) ha
    let R := S.image (act δ u)
    have hsub : R \ G ⊆ ((S \ G).erase x).image (act δ u) := by
      intro y hy
      obtain ⟨hy,hn⟩ := Finset.mem_sdiff.mp hy
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_image.mpr ⟨p, Finset.mem_erase.mpr ⟨fun e => hn (e.symm ▸ he),
        Finset.mem_sdiff.mpr ⟨hp,fun h' => hn (hc p h' u)⟩⟩,rfl⟩
    have lt : (R \ G).card < j := by
      have := (Finset.card_le_card hsub).trans Finset.card_image_le
      rw [Finset.card_erase_of_mem hx] at this
      omega
    obtain ⟨v,hv,hg⟩ := ih _ lt R rfl
    have hj : j ≤ n-G.card := by
      rw [← h]
      have hs := Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.subset_univ S) (Finset.Subset.refl G))
      simpa [Finset.card_sdiff_of_subset (Finset.subset_univ G)] using hs
    have ht := tri_mono (show n-G.card-j+1 ≤ n-G.card-(R \ G).card by omega)
    rw [tri_step] at ht
    refine ⟨u ++ v,by rw [List.length_append]; omega,fun p hp => ?_⟩
    rw [join]
    exact hg _ (Finset.mem_image_of_mem _ hp)

private def Solved (n : ℕ) := ∀ k (δ : Aut n k), (∃ w, Reset δ w) →
  ∀ S : Finset (Fin n), S.Nonempty → Merge δ S (D n S.card)

private lemma sink (hr : ∃ w, Reset δ w) (hn : 2 ≤ n)
    (ih : ∀ m < n, Solved m) (S : Finset (Fin n)) (hs : 2 ≤ S.card)
    (hsc : ¬ SC δ) : Merge δ S (D n S.card) := by
  classical
  obtain ⟨v,q,hq⟩ := hr
  let G := Finset.univ.filter (fun x => ∃ w, act δ w q = x)
  have mem : ∀ x, x ∈ G ↔ ∃ w, act δ w q = x := by simp [G]
  have hq' : q ∈ G := (mem q).mpr ⟨[],rfl⟩
  have hc : ∀ x ∈ G, ∀ w, act δ w x ∈ G := by
    intro x hx w
    obtain ⟨u,rfl⟩ := (mem x).mp hx
    exact (mem _).mpr ⟨u ++ w,join _ _ _ _⟩
  have hm : G.card < n := by
    by_contra! e
    have eq : G = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa)
    apply hsc
    intro x y
    obtain ⟨w,hw⟩ := (mem y).mp (by simp [eq])
    exact ⟨v ++ w,by rw [join,hq,hw]⟩
  obtain ⟨u,hu,he⟩ := sinkWord G (fun x => ⟨v,by rw [hq]; exact hq'⟩) hc S
  let e := (Fintype.equivFinOfCardEq (show Fintype.card G = G.card by simp)).symm
  let f : Fin G.card → Fin n := fun i => (e i).val
  let γ : Aut G.card k := fun i a => e.symm ⟨δ (f i) a,hc _ (e i).property [a]⟩
  have hf : ∀ p a, f (γ p a) = δ (f p) a := by simp [γ,f]
  have inj : Function.Injective f := Subtype.val_injective.comp e.injective
  have reset : Reset γ v := by
    refine ⟨e.symm ⟨q,hq'⟩, fun i => inj ?_⟩
    rw [transport f hf, hq]
    simp [f]
  let R := S.image (act δ u)
  let g : Fin n → Fin G.card := fun p =>
    e.symm (if h : p ∈ G then ⟨p,h⟩ else ⟨q,hq'⟩)
  have fg : ∀ p ∈ R, f (g p) = p := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    simp [f,g,he x hx]
  have hr' : R.Nonempty := (Finset.card_pos.mp (by omega : 0 < S.card)).image _
  obtain ⟨w,hw,z,hz⟩ := ih _ hm k γ ⟨v,reset⟩ _ (hr'.image g)
  have bound : T (n-G.card) + D G.card (R.image g).card ≤ D n S.card := by
    have a := size (R.image g)
    have b : (R.image g).card ≤ S.card := Finset.card_image_le.trans Finset.card_image_le
    by_cases c : (R.image g).card ≤ 1
    · rw [D, if_pos c, add_zero]
      have hpos := Finset.card_pos.mpr (show G.Nonempty from ⟨q,hq'⟩)
      exact (tri_mono (by omega : n-G.card ≤ n-1)).trans
        ((pair_le hn).trans (monoD hs (size S)))
    rw [add_comm]
    exact (grow (by omega) a hm.le).trans (monoD b (size S))
  refine chain u (δ := δ) (a := D G.card (R.image g).card) ⟨w,hw,f z,?_⟩ (by omega)
  intro p hp
  rw [← hz _ (Finset.mem_image_of_mem g hp), transport f hf, fg p hp]

private lemma halves (hn : 3 ≤ n) :
    D n ((n+1)/2) + D n (n/2+1) ≤ L n ∧ D n (n/2+1) < L n := by
  have h := poly (n := n) (s := n/2+1) (by omega) (by omega) (by omega)
  have eq : L n + 1 = 2*n*(n-1) := Nat.sub_add_cancel (by
    have := Nat.mul_le_mul (show 1 ≤ 2*n by omega) (show 1 ≤ n-1 by omega)
    omega)
  rcases show n = 2*(n/2) ∨ n = 2*(n/2)+1 by omega with e | e
  · have ha : D n ((n+1)/2) = (n-1)*(n-2) := by
      rw [show (n+1)/2 = n/2 by omega]
      have hb := boundary (show 2 ≤ n/2 by omega)
      rw [← e] at hb
      exact hb
    rw [ha]
    generalize n/2 = q at h e ⊢
    rw [e] at h eq hn ⊢
    zify [show 1 ≤ 2*q by omega,show 2 ≤ 2*q by omega] at h eq hn ⊢
    constructor <;> nlinarith
  · rw [show (n+1)/2 = n/2+1 by omega]
    generalize n/2 = q at h e ⊢
    rw [e] at h eq hn ⊢
    zify [show 1 ≤ 2*q+1 by omega] at h eq hn ⊢
    constructor <;> nlinarith

private lemma resetCost (_hr : ∃ w, Reset δ w) (hn : 2 ≤ n)
    (ih : ∀ S : Finset (Fin n), S.Nonempty → S.card ≤ n/2+1 → Merge δ S (D n S.card)) :
    ∃ w, List.length w ≤ L n ∧ Reset δ w := by
  let U := (Finset.univ : Finset (Fin n))
  have cu : U.card = n := by simp [U]
  have nu := Finset.card_pos.mp (by omega : 0 < U.card)
  by_cases h : n = 2
  · obtain ⟨w,hw,q,hq⟩ := ih U nu (by omega)
    exact ⟨w,hw.trans (by rw [cu,h]; decide),q,fun p => hq p (Finset.mem_univ _)⟩
  obtain ⟨S,_,hs⟩ := Finset.exists_subset_card_eq (show (n+1)/2 ≤ U.card by omega)
  obtain ⟨u,hu,q,hq⟩ := ih S (Finset.card_pos.mp (by omega)) (by omega)
  let R := U.image (act δ u)
  have cr : R.card ≤ n/2+1 := by
    have sub : R ⊆ insert q ((U \ S).image (act δ u)) := by
      intro x hx
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
      by_cases e : p ∈ S
      · exact Finset.mem_insert.mpr (.inl (hq p e))
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hp,e⟩))
    have ha := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
    have hb : ((U \ S).image (act δ u)).card ≤ (U \ S).card := Finset.card_image_le
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin] at hb
    omega
  have goal := chain u (S := U) (δ := δ) (b := L n) (ih R (nu.image _) cr) (by
    rw [hs] at hu
    exact (Nat.add_le_add hu (monoD cr (by omega : n/2+1 ≤ n))).trans (halves (by omega)).1)
  obtain ⟨w,hw,z,hz⟩ := goal
  exact ⟨w,hw,z,fun p => hz p (Finset.mem_univ _)⟩

private def fiber (f : Fin n → Fin m) (i : Fin m) :=
  Finset.univ.filter fun x => f x = i

private lemma blockCount (f : Fin n → Fin m) (b : ℕ)
    (hb : ∀ i, b ≤ (fiber f i).card) :
    m*b ≤ n ∧ m*b + m ≤ n + (Finset.univ.filter fun i => (fiber f i).card = b).card := by
  have sum : ∑ i, (fiber f i).card = n := by
    simpa [fiber] using (Finset.card_eq_sum_card_fiberwise (f := f)
      (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
  constructor
  · simpa [sum] using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i))
  have le : ∑ _i : Fin m, (b+1) ≤ ∑ i, ((fiber f i).card +
      if (fiber f i).card = b then 1 else 0) := by
    apply Finset.sum_le_sum
    intro i _
    have := hb i
    split <;> omega
  simpa [Finset.sum_add_distrib, sum, ← Finset.sum_filter, Nat.mul_add] using le

private lemma blockPath (hsc : SC δ) (G : Finset (Fin n)) (hg : G.Nonempty) (q : Fin n) :
    ∃ w : List (Fin k), w.length + G.card ≤ n ∧ act δ w q ∈ G := by
  by_cases h : q ∈ G
  · exact ⟨[], by simpa using size G,h⟩
  obtain ⟨y,hy⟩ := hg
  have ha : ∀ x, ∃ w, act δ w x ∈ G := by
    intro x
    obtain ⟨w,hw⟩ := hsc x y
    exact ⟨w,by rw [hw]; exact hy⟩
  obtain ⟨w,hw,x,hx,he⟩ := path G {q} (by simp) (by simpa) ha
  rw [Finset.card_singleton] at hw
  rw [Finset.mem_singleton.mp hx] at he
  exact ⟨w,by omega,he⟩

private lemma upperPay {b s : ℕ} (hm : 2 ≤ m) (hb : 2 ≤ b) (hc : m*b ≤ n)
    (hs : s ≤ n) (hu : n < 2*s) : b < s ∧ L m + (m-1) + D n b ≤ D n s := by
  have h₁ : 2*b ≤ n := (Nat.mul_le_mul_right b hm).trans hc
  have h₂ : 2*m ≤ n := by nlinarith
  have h₃ := (large (by omega) hs hu).1
  have hd : D n b + (m-1)*(n-1) ≤ (n-1)^2 := by
    rw [low hb h₁]
    have h := compareB (n := n) (s := b) (by omega) (by omega) (m-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at h
    have t := Nat.mul_le_mul_left (m-1) (show b*m+1 ≤ n+1 by nlinarith)
    zify [show 1 ≤ n by omega,show 1 ≤ m by omega] at h t ⊢
    linarith
  have h₄ : L m + 1 = 2*m*(m-1) := Nat.sub_add_cancel (by
    have := Nat.mul_le_mul (show 1 ≤ 2*m by omega) (show 1 ≤ m-1 by omega)
    omega)
  refine ⟨by omega,?_⟩
  have e := Nat.mul_le_mul_left m h₂
  zify [show 1 ≤ n by omega,show 1 ≤ m by omega] at h₃ hd h₄ e ⊢
  linarith

private lemma quotientMerge {γ : Aut m k} (f : Fin n → Fin m)
    (onto : Function.Surjective f) (hf : ∀ p a, f (δ p a) = γ (f p) a)
    (hr : ∃ w, Reset δ w) (hsc : SC δ) (hm : 2 ≤ m) (ih : Solved m)
    (S : Finset (Fin n)) (hs : S.Nonempty) (b : ℕ)
    (hb : ∀ i, b ≤ (fiber f i).card) (he : ∃ i, (fiber f i).card = b) :
    ∃ w : List (Fin k), w.length ≤ min (D m (min S.card m)) (L m) + (m-1) ∧
      (b = 1 → w.length ≤ D m (min S.card m) + (n-m)) ∧
      (S.image (act δ w)).card ≤ b := by
  have rg : ∃ w, Reset γ w := by
    obtain ⟨w,q,hq⟩ := hr
    refine ⟨w,f q,fun x => ?_⟩
    obtain ⟨p,rfl⟩ := onto x
    rw [← transport f hf,hq]
  have cg : SC γ := by
    intro x y
    obtain ⟨p,rfl⟩ := onto x
    obtain ⟨q,rfl⟩ := onto y
    obtain ⟨w,hw⟩ := hsc p q
    exact ⟨w,by rw [← transport f hf,hw]⟩
  have mer : Merge γ (S.image f) (min (D m (min S.card m)) (L m)) := by
    rcases le_total (D m (min S.card m)) (L m) with h | h
    · rw [min_eq_left h]
      exact weaken (ih k γ rg _ (hs.image f))
        (monoD (le_min Finset.card_image_le (size _)) (min_le_right _ _))
    rw [min_eq_right h]
    obtain ⟨u,hu,q,hq⟩ := resetCost rg hm (fun R hR _ => ih _ _ rg R hR)
    exact ⟨u,hu,q,fun p _ => hq p⟩
  obtain ⟨u,hu,q,hq⟩ := mer
  let G := Finset.univ.filter fun i => (fiber f i).card = b
  have hg : G.Nonempty := by
    obtain ⟨i,hi⟩ := he
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  obtain ⟨v,hv,he'⟩ := blockPath cg G hg q
  have := Finset.card_pos.mpr hg
  refine ⟨u ++ v,by rw [List.length_append]; omega,?_,?_⟩
  · intro e
    have t : m*b+m ≤ n+G.card := (blockCount f b hb).2
    rw [e, mul_one] at t
    rw [List.length_append]
    omega
  rw [← (Finset.mem_filter.mp he').2]
  apply Finset.card_le_card
  intro x hx
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
    rw [transport f hf, join, hq _ (Finset.mem_image_of_mem f hp)]⟩

-- If every gap is at most q+1 and the long gaps end early, at most
-- r of the internal gaps can have length q+1.
private lemma gapSum (q r : ℕ) (S : Finset ℕ) (hs : S.Nonempty)
    (h : ∀ x ∈ S, ∀ y ∈ S, y < x → (∀ p ∈ S, p ≤ y ∨ x ≤ p) →
      x ≤ y+q ∨ (x = y+(q+1) ∧ x < (q+1)*r)) :
    ∃ t, (t = 0 ∨ t < r) ∧ (q+1)*t ≤ S.max' hs ∧
      S.max' hs + q ≤ S.min' hs + q*S.card + t := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    let x := S.max' hs
    have hx : x ∈ S := Finset.max'_mem _ _
    let R := S.erase x
    have hc : R.card + 1 = S.card := Finset.card_erase_add_one hx
    rcases R.eq_empty_or_nonempty with he | hr
    · rw [he, Finset.card_empty] at hc
      have eq : S.max' hs = S.min' hs :=
        Finset.card_le_one.mp (by omega : S.card ≤ 1) _ hx _ (Finset.min'_mem _ _)
      exact ⟨0,by omega,by simp,by rw [eq,← hc]; simp⟩
    have sub : R ⊆ S := Finset.erase_subset _ _
    have lt : ∀ z ∈ R, z < x := fun z hz =>
      lt_of_le_of_ne (Finset.le_max' _ _ (sub hz)) (Finset.mem_erase.mp hz).1
    have hm : S.min' hs = R.min' hr := by
      apply le_antisymm (Finset.min'_le _ _ (sub (Finset.min'_mem _ _)))
      have hl := lt _ (Finset.min'_mem R hr)
      have hm' := Finset.min'_le S _ (sub (Finset.min'_mem R hr))
      exact Finset.min'_le _ _ (Finset.mem_erase.mpr ⟨(hm'.trans_lt hl).ne,Finset.min'_mem _ _⟩)
    obtain ⟨t,ht,hy,hb⟩ := ih R (Finset.erase_ssubset hx) hr (by
      intro u hu v hv hvu hg
      apply h u (sub hu) v (sub hv) hvu
      intro p hp
      by_cases e : p = x
      · exact Or.inr (e ▸ (lt u hu).le)
      exact hg p (Finset.mem_erase.mpr ⟨e,hp⟩))
    have hy' := lt _ (Finset.max'_mem R hr)
    have hh := h x hx _ (sub (Finset.max'_mem R hr)) hy' (by
      intro p hp
      by_cases e : p = x
      · exact Or.inr e.ge
      exact Or.inl (Finset.le_max' R p (Finset.mem_erase.mpr ⟨e,hp⟩)))
    rw [hm, ← hc, Nat.mul_add, Nat.mul_one]
    change ∃ t, (t = 0 ∨ t < r) ∧ (q+1)*t ≤ x ∧ x + q ≤ R.min' hr + (q*R.card+q)+t
    rcases hh with hh | ⟨hh,he'⟩
    · exact ⟨t,ht,by omega,by omega⟩
    have ht' : t+1 < r := by
      by_contra! ht'
      have := Nat.mul_le_mul_left (q+1) ht'
      rw [Nat.mul_add,Nat.mul_one] at this
      omega
    refine ⟨t+1,Or.inr ht',?_,by omega⟩
    rw [Nat.mul_add,Nat.mul_one]
    omega

private def dist (n x p : ℕ) := if x ≤ p then p-x else n+p-x

private lemma gap (S : Finset ℕ) (hs : S.Nonempty) (hn : ∀ x ∈ S, x < n)
    (q r : ℕ) (he : n = q*S.card+r+1) :
    ∃ x ∈ S, ∀ p ∈ S, dist n x p + (q+1) ≤ n ∧
      (dist n x p + (q+1) < n ∨ (q+1)*r ≤ x) := by
  by_contra! bad
  have h : ∀ x ∈ S, ∀ y ∈ S, y < x → (∀ p ∈ S, p ≤ y ∨ x ≤ p) →
      x ≤ y+q ∨ (x = y+(q+1) ∧ x < (q+1)*r) := by
    intro x hx y _ _ hg
    obtain ⟨p,hp,hp'⟩ := bad x hx
    have := hn p hp
    have := hn x hx
    have := hg p hp
    unfold dist at hp'
    split at hp' <;> omega
  obtain ⟨t,ht,_,hb⟩ := gapSum q r S hs h
  obtain ⟨p,hp,hp'⟩ := bad _ (Finset.min'_mem S hs)
  rw [dist,if_pos (Finset.min'_le S _ hp)] at hp'
  have hmin := Finset.min'_le S p hp
  have := Finset.le_max' S p hp
  by_cases h0 : r = 0
  · rw [h0,mul_zero] at hp'
    omega
  omega

private lemma rotate (e : Fin n ≃ Fin n) (a : Fin k)
    (ha : ∀ p, (e (δ p a)).val = ((e p).val+1)%n) (t : ℕ) (p : Fin n) :
    (e (act δ (List.replicate t a) p)).val = ((e p).val + t)%n := by
  induction t with
  | zero => simp [act,Nat.mod_eq_of_lt (e p).isLt]
  | succ t ih =>
    rw [List.replicate_succ', join]
    change (e (δ _ a)).val = _
    rw [ha, ih, Nat.mod_add_mod, Nat.add_assoc]

private lemma squeeze (e : Fin n ≃ Fin n) (a b : Fin k)
    (ha : ∀ p, (e (δ p a)).val = ((e p).val+1)%n)
    (hb : ∀ p, (e (δ p b)).val = if (e p).val = n-1 then 0 else (e p).val)
    (x : ℕ) (hx : x < n) (p : Fin n) :
    (e (act δ (List.replicate (n-1-x) a ++ [b]) p)).val = dist n x (e p).val - 1 := by
  rw [join]
  change (e (δ _ b)).val = _
  rw [hb, rotate e a ha]
  have hp := (e p).isLt
  unfold dist
  by_cases h : (e p).val ≤ x
  · rw [Nat.mod_eq_of_lt (by omega)]
    split_ifs <;> omega
  rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  split_ifs <;> omega

private lemma sweep (e : Fin n ≃ Fin n) (a b : Fin k)
    (ha : ∀ p, (e (δ p a)).val = ((e p).val+1)%n)
    (hb : ∀ p, (e (δ p b)).val = if (e p).val = n-1 then 0 else (e p).val)
    (hn : 0 < n) (d : ℕ) :
    ∃ w : List (Fin k), w.length = n*d ∧ ∀ p, (e p).val ≤ d → (e (act δ w p)).val = 0 := by
  induction d with
  | zero => exact ⟨[],by simp,fun _ h => Nat.eq_zero_of_le_zero h⟩
  | succ d ih =>
    obtain ⟨w,hw,h⟩ := ih
    refine ⟨(List.replicate (n-1-0) a ++ [b]) ++ w,?_,fun p hp => ?_⟩
    · simp only [List.length_append,List.length_replicate,List.length_cons,List.length_nil,
        Nat.sub_zero,hw,Nat.mul_succ]
      omega
    rw [join]
    apply h
    rw [squeeze e a b ha hb 0 hn, dist, if_pos (Nat.zero_le _)]
    omega

private lemma cycleBudget {s q r x d : ℕ} (hs : 2 ≤ s) (hn : s ≤ n)
    (hq : q = (n-1)/s) (he : n = q*s+r+1) (hr : r < s)
    (hx : x < n) (hd : d + (q+1) ≤ n)
    (hh : d + (q+1) < n ∨ (q+1)*r ≤ x) :
    n-x + n*(d-1) ≤ D n s := by
  have le : B n s ≤ D n s := by
    by_cases h : 2*s ≤ n
    · rw [low hs h]
    exact (Nat.sub_le _ _).trans (large hs hn (by omega)).2
  have hb := (budget (by omega : 1 ≤ s) hn).2
  rw [← hq] at hb
  have eq : B n s + n*(q+1) + (q+1)*r = n*n := by
    have he' := congrArg (q * ·) he
    zify [show 1 ≤ n by omega] at hb he he' ⊢
    linarith
  have cq : (q+1)*r ≤ n := by nlinarith
  by_cases z : d = 0
  · rw [z,Nat.zero_sub,Nat.mul_zero]
    have pos : n ≤ D n 2 := by
      by_cases h : n < 4
      · have : 2 ≤ n := by omega
        interval_cases n <;> norm_num [D,T]
      rw [pairD (by omega)]
      have ht := twice (n-1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at ht
      nlinarith [Nat.mul_le_mul_right n (by omega : 2 ≤ n-1)]
    exact (Nat.sub_le _ _).trans (pos.trans (monoD hs hn))
  apply le_trans _ le
  have mul := congrArg (n * ·) (Nat.sub_add_cancel (by omega : 1 ≤ d))
  rcases hh with h | h
  · nlinarith only [eq,mul,cq,Nat.mul_le_mul_left n (show d+(q+1)+1 ≤ n from h), Nat.sub_le n x]
  · have t := Nat.sub_add_cancel hx.le
    nlinarith only [eq,mul,h,Nat.mul_le_mul_left n hd,t]

private lemma cyclic (S : Finset (Fin n)) (hs : 2 ≤ S.card)
    (e : Fin n ≃ Fin n) (a b : Fin k)
    (ha : ∀ p, (e (δ p a)).val = ((e p).val+1)%n)
    (hb : ∀ p, (e (δ p b)).val = if (e p).val = n-1 then 0 else (e p).val) :
    Merge δ S (D n S.card) := by
  let P := S.image (fun p => (e p).val)
  have hc : P.card = S.card := Finset.card_image_of_injective _
    (Fin.val_injective.comp e.injective)
  have hp : P.Nonempty := Finset.card_pos.mp (by omega)
  have hn : ∀ x ∈ P, x < n := by
    intro x hx
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hx
    exact (e p).isLt
  let q := (n-1)/S.card
  let r := (n-1)%S.card
  have sn := size S
  have eq : n = q*S.card+r+1 := by
    rw [Nat.mul_comm]
    have := Nat.div_add_mod (n-1) S.card
    unfold q r
    omega
  obtain ⟨x,hx,hgap⟩ := gap P hp hn q r (by rw [hc,← eq])
  obtain ⟨y,hy,hmax⟩ := Finset.exists_max_image P (dist n x) hp
  obtain ⟨v,hv,hw⟩ := sweep e a b ha hb (by omega) (dist n x y - 1)
  let u := List.replicate (n-1-x) a ++ [b]
  have lt := hn x hx
  have len : u.length = n-x := by simp [u]; omega
  refine ⟨u ++ v,?_,e.symm ⟨0,by omega⟩,fun p h => e.injective (Fin.ext ?_)⟩
  · rw [List.length_append,len,hv]
    exact cycleBudget hs sn rfl eq (Nat.mod_lt _ (by omega)) lt (hgap y hy).1 (hgap y hy).2
  rw [Equiv.apply_symm_apply, join]
  apply hw
  rw [squeeze e a b ha hb x lt]
  exact Nat.sub_le_sub_right (hmax _ (Finset.mem_image_of_mem _ h)) _

/-- Small subsets in strongly connected automata with no inexpensive quotient. -/
def H1 : Prop :=
  let d := fun n s : ℕ => if s ≤ 1 then 0 else if 2*s ≤ n then
    (n-1)^2 - ceilDiv (n-s) s * (2*n - s * ceilDiv n s - 1)
    else (2*s-1)*(2*s-2) - (2*s-n)*(2*s-n+1)/2
  ∀ (n k : ℕ) (δ : Aut n k), (∃ w, Reset δ w) →
    (∀ x y, ∃ w, act δ w x = y) →
    (∀ j < k, ∀ f : Fin j → Fin k, ¬ ∃ w, Reset (fun x a => δ x (f a)) w) →
    k ≤ (n-1)*(n-1+1)/2 →
    (¬ ∃ (e : Fin n ≃ Fin n) (a b : Fin k),
      (∀ p, (e (δ p a)).val = ((e p).val+1)%n) ∧
      ∀ p, (e (δ p b)).val = if (e p).val = n-1 then 0 else (e p).val) →
    ∀ S : Finset (Fin n), let s := S.card
    3 ≤ s →
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ w : List (Fin k),
      w.length + d n (s-1) ≤ d n s → act δ w x ≠ act δ w y) →
    2*s ≤ n →
    (∀ m, 2 ≤ m → m < n → ∀ (γ : Aut m k) (f : Fin n → Fin m),
      Function.Surjective f → (∀ p a, f (δ p a) = γ (f p) a) →
      let size := fun i => (Finset.univ.filter fun x => f x = i).card
      ∀ b, (∀ i, b ≤ size i) → (∃ i, size i = b) →
        2 ≤ b ∧ (b < s → d n s < min (d m (min s m)) (2*m*(m-1)-1) + (m-1) + d n b)) →
    ∃ w : List (Fin k), w.length ≤ d n s ∧ ∃ z, ∀ p ∈ S, act δ w p = z

/-- Above half, only automata with no nontrivial preserved partition remain. -/
def H2 : Prop :=
  let d := fun n s : ℕ => if s ≤ 1 then 0 else if 2*s ≤ n then
    (n-1)^2 - ceilDiv (n-s) s * (2*n - s * ceilDiv n s - 1)
    else (2*s-1)*(2*s-2) - (2*s-n)*(2*s-n+1)/2
  ∀ (n k : ℕ) (δ : Aut n k), (∃ w, Reset δ w) →
    (∀ x y, ∃ w, act δ w x = y) →
    (∀ j < k, ∀ f : Fin j → Fin k, ¬ ∃ w, Reset (fun x a => δ x (f a)) w) →
    k ≤ (n-1)*(n-1+1)/2 →
    (¬ ∃ (e : Fin n ≃ Fin n) (a b : Fin k),
      (∀ p, (e (δ p a)).val = ((e p).val+1)%n) ∧
      ∀ p, (e (δ p b)).val = if (e p).val = n-1 then 0 else (e p).val) →
    ∀ S : Finset (Fin n), let s := S.card
    3 ≤ s →
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ w : List (Fin k),
      w.length + d n (s-1) ≤ d n s → act δ w x ≠ act δ w y) →
    n < 2*s → d n s < 2*n*(n-1)-1 →
    (¬ ∃ w : List (Fin k), w.length ≤ (n-1)^2 ∧ Reset δ w) →
    (∀ m, 2 ≤ m → m < n → ∀ (γ : Aut m k) (f : Fin n → Fin m),
      Function.Surjective f → (∀ p a, f (δ p a) = γ (f p) a) → False) →
    ∃ w : List (Fin k), w.length ≤ d n s ∧ ∃ z, ∀ p ∈ S, act δ w p = z

variable {S : Finset (Fin n)}

private lemma partitionRules (hr : ∃ w, Reset δ w) (hsc : SC δ) (hs : 3 ≤ S.card)
    (bad : ¬ Merge δ S (D n S.card)) (ih : ∀ m < n, Solved m)
    (sub : ∀ R : Finset (Fin n), R.Nonempty → R.card < S.card → Merge δ R (D n R.card))
    (hm : 2 ≤ m) (lt : m < n) (γ : Aut m k) (f : Fin n → Fin m)
    (onto : Function.Surjective f) (hf : ∀ p a, f (δ p a) = γ (f p) a)
    (b : ℕ) (hb : ∀ i, b ≤ (fiber f i).card) (he : ∃ i, (fiber f i).card = b) :
    2 ≤ b ∧ 2*S.card ≤ n ∧ (b < S.card →
      D n S.card < min (D m (min S.card m)) (L m) + (m-1) + D n b) := by
  have sn := size S
  have ns := Finset.card_pos.mp (by omega : 0 < S.card)
  obtain ⟨w,hw,h₁,hc⟩ := quotientMerge f onto hf hr hsc hm (ih m lt) S ns b hb he
  have nr := ns.image (act δ w)
  have pos := Finset.card_pos.mpr nr
  have bound : m*b ≤ n := (blockCount f b hb).1
  have htwo : 2 ≤ b := by
    by_contra! e
    have cost := h₁ (by omega)
    have h := grow (by omega : 2 ≤ min S.card m) (min_le_right _ _) lt.le
    have h' := monoD (min_le_left S.card m) sn
    obtain ⟨q,hq⟩ := smallSet (by omega : 0 < n) (hc.trans (by omega))
    exact bad ⟨w,by have := tri_ge (n-m); omega,q,fun p hp =>
      hq _ (Finset.mem_image_of_mem _ hp)⟩
  have expensive : b < S.card →
      D n S.card < min (D m (min S.card m)) (L m) + (m-1) + D n b := by
    intro h
    by_contra! le
    exact bad (chain w (weaken (sub _ nr (by omega)) (monoD hc (by omega : b ≤ n))) (by omega))
  refine ⟨htwo,?_,expensive⟩
  by_contra! h
  obtain ⟨a,c⟩ := upperPay hm htwo bound sn h
  have := expensive a
  omega

private lemma core (h₁ : H1) (h₂ : H2) (hr : ∃ w, Reset δ w) (hs : 3 ≤ S.card)
    (ih : ∀ m < n, Solved m)
    (sub : ∀ R : Finset (Fin n), R.Nonempty → R.card < S.card → Merge δ R (D n R.card))
    (minimal : ∀ j < k, ∀ f : Fin j → Fin k, ¬ ∃ w, Reset (fun x a => δ x (f a)) w) :
    Merge δ S (D n S.card) := by
  have sn := size S
  have hn : 3 ≤ n := by omega
  by_contra bad
  have sc : SC δ := by
    by_contra h
    exact bad (sink hr (by omega) ih S (by omega) h)
  have bound := letters hr (by omega) minimal
  have noCycle : ¬ ∃ (e : Fin n ≃ Fin n) (a b : Fin k),
      (∀ p, (e (δ p a)).val = ((e p).val+1)%n) ∧
      ∀ p, (e (δ p b)).val = if (e p).val = n-1 then 0 else (e p).val := by
    rintro ⟨e,a,b,ha,hb⟩
    exact bad (cyclic S (by omega) e a b ha hb)
  have hard : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ w : List (Fin k),
      w.length + D n (S.card-1) ≤ D n S.card → act δ w x ≠ act δ w y := by
    intro x hx y hy ne w cost eq
    have lt := drop hx hy ne eq
    have nr := (show S.Nonempty from ⟨x,hx⟩).image (act δ w)
    exact bad (chain w (weaken (sub _ nr lt)
      (monoD (by omega : (S.image (act δ w)).card ≤ S.card-1) (by omega))) cost)
  by_cases small : 2*S.card ≤ n
  · apply bad
    refine h₁ n k δ hr sc minimal bound noCycle S hs hard small ?_
    intro m hm lt γ f onto hf _size b hb he
    obtain ⟨h,_,cost⟩ := partitionRules hr sc hs bad ih sub hm lt γ f onto hf b hb he
    exact ⟨h,cost⟩
  have below : D n S.card < L n := by
    by_contra! h
    have lt : n/2+1 < S.card := by
      by_contra! e
      have := monoD e (by omega : n/2+1 ≤ n)
      have := (halves hn).2
      omega
    obtain ⟨w,hw,q,hq⟩ := resetCost hr (by omega) (fun R hR le => sub R hR (by omega))
    exact bad ⟨w,hw.trans h,q,fun p _ => hq p⟩
  apply bad
  refine h₂ n k δ hr sc minimal bound noCycle S hs hard (by omega) below ?_ ?_
  · rintro ⟨w,hw,q,hq⟩
    exact bad ⟨w,hw.trans (large (by omega) sn (by omega)).2,q,fun p _ => hq p⟩
  intro m hm lt γ f onto hf
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin m))
    (fun i => (fiber f i).card) ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
  exact small (partitionRules hr sc hs bad ih sub hm lt γ f onto hf _
    (fun j => hi j (Finset.mem_univ _)) ⟨i,rfl⟩).2.1

private lemma allSizes (h₁ : H1) (h₂ : H2) (n : ℕ) : Solved n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    suffices aux : ∀ s k, ∀ δ : Aut n k, (∃ w, Reset δ w) →
        ∀ S : Finset (Fin n), S.Nonempty → S.card = s → Merge δ S (D n S.card) from
      fun k δ hr S hs => aux _ k δ hr S hs rfl
    intro s
    induction s using Nat.strong_induction_on with
    | h s ihs =>
      intro k
      induction k using Nat.strong_induction_on with
      | h k ik =>
        intro δ hr S hs eq
        have sn := size S
        have sp := Finset.card_pos.mpr hs
        by_cases h : S.card ≤ 1
        · exact ⟨[],Nat.zero_le _,smallSet (by omega) h⟩
        by_cases hp : S.card = 2
        · obtain ⟨_,_,h'⟩ := pairs hr (by omega)
          obtain ⟨w,_,hw,hq⟩ := h' S hp.le
          exact ⟨w,hw.trans (by rw [hp]; exact pair_le (by omega)),hq⟩
        by_contra bad
        apply bad
        apply core h₁ h₂ hr (by omega) ih (fun R hR lt => ihs _ (lt.trans_eq eq) k δ hr R hR rfl)
        intro j hj f hreset
        obtain ⟨w,hw,q,hq⟩ := ik j hj _ hreset S hs eq
        exact bad ⟨w.map f,by simpa using hw,q,fun p hsp => (liftWord f w p).trans (hq p hsp)⟩

theorem main : H1 → H2 → OMA.R_sync_cardoso_subset_bound_R1.H2 := by
  intro h₁ h₂ n k δ hr S hs hh
  have hn := size S
  obtain ⟨w,hw,hq⟩ := allSizes h₁ h₂ n k δ hr S (Finset.card_pos.mp (by omega))
  rw [low hs hh] at hw
  exact ⟨w,(Nat.add_le_add_right hw _).trans_eq (budget (by omega) hn).1,hq⟩

end OMA.R_sync_cardoso_subset_bound_R1_H2_R1
