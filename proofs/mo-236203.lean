import OMAStatements.S_mo_236203

open Finset
namespace OMAProof
open OMA.S_mo_236203

private def C (f : ℕ → ℕ) (n a : ℕ) : ℕ :=
  ((Icc 1 n).filter (fun x => f x = a)).card

private lemma pos_eq (f : ℕ → ℕ) (n : ℕ) : Pos f n = C f n (f n) := rfl

private lemma C_step (f : ℕ → ℕ) (n a : ℕ) :
    C f (n+1) a = C f n a + if f (n+1) = a then 1 else 0 := by
  have hi : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
    ext x
    simp only [mem_Icc, mem_insert]
    omega
  have hn : n+1 ∉ (Icc 1 n).filter (fun x => f x = a) := by simp
  unfold C
  rw [hi, filter_insert]
  split_ifs
  · rw [card_insert_of_notMem hn]
  · omega

private lemma C_mono (f : ℕ → ℕ) {n m : ℕ} (h : n ≤ m) (a : ℕ) : C f n a ≤ C f m a := by
  apply card_le_card
  intro x hx
  simp only [mem_filter, mem_Icc] at hx ⊢
  exact ⟨⟨hx.1.1, hx.1.2.trans h⟩, hx.2⟩

private lemma rank_pos (f : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) : 0 < Pos f n := by
  apply card_pos.mpr
  exact ⟨n, by simp [mem_Icc, hn]⟩

private lemma rank_strict (f : ℕ → ℕ) {x y : ℕ} (hxy : x < y)
    (he : f x = f y) : Pos f x < Pos f y := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : y ≠ 0)
  have hm := C_mono f (show x ≤ m by omega) (f (m+1))
  rw [pos_eq, pos_eq, he, C_step]
  simp only [ite_true]
  exact Nat.lt_succ_of_le hm

private lemma rank_inj (f : ℕ → ℕ) {x y : ℕ}
    (he : f x = f y) (hr : Pos f x = Pos f y) : x = y := by
  rcases lt_trichotomy x y with h | h | h
  · have := rank_strict f h he; omega
  · exact h
  · have := rank_strict f h he.symm; omega

private lemma rank_exists (f : ℕ → ℕ) (n a k : ℕ) (hk : 0 < k) (hc : k ≤ C f n a) :
    ∃ x, 1 ≤ x ∧ x ≤ n ∧ f x = a ∧ Pos f x = k := by
  induction n with
  | zero => simp [C] at hc; omega
  | succ n ih =>
    by_cases h : k ≤ C f n a
    · obtain ⟨x,hx,hxn,ha,hr⟩ := ih h
      exact ⟨x,hx,by omega,ha,hr⟩
    · have hs := C_step f n a
      have ha : f (n+1) = a := by
        by_contra he
        simp [he] at hs
        omega
      refine ⟨n+1, by omega, by omega, ha, ?_⟩
      rw [pos_eq, ha]
      simp [ha] at hs
      omega

-- Every value of f present in level l is also present in each positive level k ≤ l.
private lemma level_antitone (f : ℕ → ℕ) (n : ℕ) {k l : ℕ} (hk : 0 < k) (hkl : k ≤ l) :
    C (Pos f) n l ≤ C (Pos f) n k := by
  let s := (Icc 1 n).filter (fun x => Pos f x = l)
  let t := (Icc 1 n).filter (fun x => Pos f x = k)
  have inj (a : ℕ) : Set.InjOn f ↑((Icc 1 n).filter (fun x => Pos f x = a)) := by
    intro x hx y hy he
    simp only [mem_coe, mem_filter] at hx hy
    exact rank_inj f he (hx.2.trans hy.2.symm)
  have sub : s.image f ⊆ t.image f := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    have hx' : 1 ≤ x ∧ x ≤ n ∧ Pos f x = l := by
      simpa only [s, mem_filter, mem_Icc, and_assoc] using hx
    have hc : k ≤ C f n (f x) := by
      have := C_mono f hx'.2.1 (f x)
      rw [← pos_eq, hx'.2.2] at this
      omega
    obtain ⟨y,hy,hyn,he,hr⟩ := rank_exists f n (f x) k hk hc
    exact mem_image.mpr ⟨y, by simp [t, hy, hyn, hr], he⟩
  have hcard := card_le_card sub
  rw [card_image_of_injOn (inj l), card_image_of_injOn (inj k)] at hcard
  exact hcard
end OMAProof

open OMA.S_mo_236203 OMAProof in
theorem OMA.solution : type_of% @OMA.S_mo_236203.main := by
  intro f n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let g := Pos f
  let k := g (m+1)
  let j := Pos g (m+1)
  have hk : 0 < k := rank_pos f (by omega)
  have hj : 0 < j := rank_pos g (by omega)
  have step : j = C g m k + 1 := by
    dsimp [j, k]
    rw [pos_eq, C_step]
    simp
  change ((Icc 1 (m+1)).filter (fun x => Pos g x = j)).card = k
  rw [← show (Icc 1 k).card = k by simp]
  -- The j-th occurrences in g correspond exactly to its values in [1,k].
  apply card_nbij g
  · intro x hx
    simp only [mem_coe, mem_filter, mem_Icc] at hx
    simp only [mem_coe, mem_Icc]
    refine ⟨rank_pos f hx.1.1, ?_⟩
    by_contra hh
    have hg : k < g x := by omega
    have hxm : x ≤ m := by
      by_contra hh
      have : x = m+1 := by omega
      subst x
      exact (lt_irrefl k hg)
    have hc : j ≤ C g m (g x) := by
      have := C_mono g hxm (g x)
      rw [← pos_eq, hx.2] at this
      exact this
    have hd := level_antitone f m hk (Nat.le_of_lt hg)
    change C g m (g x) ≤ C g m k at hd
    omega
  · intro x hx y hy he
    simp only [mem_coe, mem_filter] at hx hy
    exact rank_inj g he (hx.2.trans hy.2.symm)
  · intro a ha
    simp only [mem_coe, mem_Icc] at ha
    have hc := level_antitone f (m+1) ha.1 ha.2
    change C g (m+1) k ≤ C g (m+1) a at hc
    have hc' : j ≤ C g (m+1) a := hc
    obtain ⟨x,hx,hxn,he,hr⟩ := rank_exists g (m+1) a j hj hc'
    exact ⟨x, by simp [hx, hxn, hr], he⟩
