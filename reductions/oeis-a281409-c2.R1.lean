import OMAStatements.S_oeis_a281409_c2

-- Credit: @huynd2210
/- Rémy Sigrist's greedy sequence, corrected target A281409-c2.
The unit-gap observation also appears in sunidhiashtekar's public desk note.
Here we construct the sequence, prove the restriction via divisors of translated
sums and turn it into three local obstructions. -/
namespace OMA.R_oeis_a281409_c2_R1
open OMA.S_oeis_a281409_c2

theorem construct (s : ℕ) (hs : 0 < s) : ∃ a : ℕ → ℕ, Greedy a s := by
  classical
  let F : (i : ℕ) → ((j : ℕ) → j < i → ℕ) → ℕ := fun i g =>
    if i = 0 then s else sInf {x | Admissible (fun j => if h : j < i then g j h else 0) i x}
  let a : ℕ → ℕ := Nat.lt_wfRel.wf.fix (C := fun _ => ℕ) F
  have eq (i : ℕ) : a i = F i (fun j _ => a j) := by
    exact WellFounded.fix_eq Nat.lt_wfRel.wf F i
  have h0 : a 0 = s := by rw [eq 0]; simp [F]
  have choose (i : ℕ) (hi : 0 < i) : a i = sInf {x | Admissible a i x} := by
    rw [eq i]
    simp only [F, if_neg hi.ne']
    congr 1
    ext x
    simp only [Set.mem_setOf_eq, Admissible]
    refine and_congr_right fun _ => and_congr ?_ ?_
    · exact forall_congr' fun j => forall_congr' fun hj => by rw [dif_pos hj]
    · exact forall_congr' fun h => by
        rw [dif_pos (show i-2 < i by omega), dif_pos (show i-1 < i by omega)]
  have step (i : ℕ) (hi : 0 < i) (hp : 0 < a (i-1)) :
      IsLeast {x | Admissible a i x} (a i) := by
    rw [choose i hi]
    suffices ne : {x | Admissible a i x}.Nonempty from
      ⟨Nat.sInf_mem ne, fun _ h => Nat.sInf_le h⟩
    let B := (Finset.range i).sup a
    let u := a (i-2)
    let v := a (i-1)
    have hv : 0 < v := hp
    have big : u+B+1 ≤ v*(u+B+1) := Nat.le_mul_of_pos_left _ hv
    refine ⟨v*(u+B+1)-u, by omega, ?_, ?_⟩
    · intro j hj
      have hj' : a j ≤ B := Finset.le_sup (f := a) (Finset.mem_range.mpr hj)
      omega
    · intro _
      exact Or.inr (Or.inl ⟨u+B+1, show u+(v*(u+B+1)-u) = v*(u+B+1) by omega⟩)
  have pos (i : ℕ) : 0 < a i := by
    induction i with
    | zero => rwa [h0]
    | succ i ih => exact (step (i+1) (by omega) ih).1.1
  exact ⟨a,h0,fun i hi => step i hi (pos _)⟩

variable {a : ℕ → ℕ} {s : ℕ}

theorem fresh (g : Greedy a s) {i j : ℕ} (h : i < j) : a i ≠ a j :=
  (g.2 j (by omega)).1.2.1 i h

theorem triple_mid (x y z : ℕ) (h : x ∣ y + z) (l : x < y+z) (u : y+z < 3*x) :
    2*x=y+z := by
  obtain ⟨k,hk⟩ := h
  have h₁ : 2 ≤ k := by
    by_contra! e
    have := Nat.mul_le_mul_left x (show k ≤ 1 by omega)
    omega
  have h₂ : k < 3 := by
    by_contra! e
    have := Nat.mul_le_mul_left x e
    omega
  rw [hk, show k=2 by omega, Nat.mul_comm]

theorem iter {b p q : ℕ} (T : ∀ i ≥ b, a (i+p) = a i + q)
    (i : ℕ) (hi : b ≤ i) (k : ℕ) : a (i+k*p) = a i + k*q := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, T _ (by omega), ih, Nat.succ_mul, Nat.add_assoc]

theorem arithmetic (g : Greedy a s) {b p q : ℕ} (hp : 0 < p)
    (T : ∀ i ≥ b, a (i+p) = a i + q) (i : ℕ) (hi : b ≤ i) :
    2*a i = a (i+1)+a (i+2) ∨ 2*a (i+1) = a i+a (i+2) ∨
      2*a (i+2) = a i+a (i+1) := by
  have hq : 0 < q := by
    have := fresh g (show i < i+p by omega)
    rw [T i hi] at this
    omega
  let k := a i + a (i+1) + a (i+2) + 1
  have big : a i + a (i+1) + a (i+2) + 1 ≤ k*q := Nat.le_mul_of_pos_right k hq
  have h : DivisibilityTriple (a (i+k*p)) (a (i+1+k*p)) (a (i+2+k*p)) := by
    have hh := (g.2 (i+2+k*p) (by omega)).1.2.2 (by omega)
    rwa [show i+2+k*p-2=i+k*p by omega, show i+2+k*p-1=i+1+k*p by omega] at hh
  rw [iter T i hi,iter T (i+1) (by omega),iter T (i+2) (by omega)] at h
  rcases h with h | h | h
  · have := triple_mid _ _ _ h (by omega) (by omega)
    omega
  · have := triple_mid _ _ _ h (by omega) (by omega)
    omega
  · have := triple_mid _ _ _ h (by omega) (by omega)
    omega


theorem hit (g : Greedy a s) {b p q : ℕ} (hq : 0 < q)
    (T : ∀ i ≥ b, a (i+p) = a i + q) (i : ℕ) (hi : b ≤ i)
    (x : ℕ) (hx : 0 < x) (hd : x ∣ a i + a (i+1)) : ∃ j, a j = x := by
  let k := 2*x
  let r := i+k*p
  have E : x ∣ a r + a (r+1) := by
    unfold r
    rw [show i+k*p+1=i+1+k*p by omega, iter T i hi, iter T (i+1) (by omega)]
    obtain ⟨m,hm⟩ := hd
    refine ⟨m+4*q,?_⟩
    unfold k
    rw [show a i+2*x*q+(a (i+1)+2*x*q) = a i+a (i+1)+4*x*q by ring, hm]
    ring
  by_contra! h
  have ha : Admissible a (r+2) x := by
    refine ⟨hx,fun j _ => h j, fun _ => ?_⟩
    rw [show r+2-2=r by omega,show r+2-1=r+1 by omega]
    exact Or.inr (Or.inr E)
  have he := (g.2 (r+2) (by omega)).2 ha
  change a (i+k*p+2) ≤ x at he
  rw [show i+k*p+2=i+2+k*p by omega,iter T (i+2) (by omega)] at he
  have hu : k ≤ k*q := Nat.le_mul_of_pos_right _ hq
  unfold k at *
  omega

theorem primitive (g : Greedy a s) {b p q : ℕ} (hq : 0 < q)
    (T : ∀ i ≥ b, a (i+p) = a i + q) (n d : ℕ) (hn : b ≤ n) (hd : 0 < d)
    (hs : ∀ i ≥ n, a i ≡ a (i+1) [MOD d]) : d = 1 := by
  have same (i : ℕ) (hi : n ≤ i) : a n ≡ a i [MOD d] := by
    induction i, hi using Nat.le_induction with
    | base => exact Nat.ModEq.refl _
    | succ i h ih => exact ih.trans (hs i h)
  let B := (Finset.range n).sup a
  have large (j : ℕ) (hj : B < a j) : n ≤ j := by
    by_contra! h
    exact hj.not_ge (Finset.le_sup (f := a) (Finset.mem_range.mpr h))
  let t := d*(B+1)
  have top : B+1 ≤ t := Nat.le_mul_of_pos_left _ hd
  let i := n+t*p
  let S := a i+a (i+1)
  have Si : B < S := by
    have := Nat.le_mul_of_pos_right t hq
    have eq : a i = a n+t*q := iter T n hn t
    unfold S
    omega
  obtain ⟨j,hj⟩ := hit g hq T i (by unfold i; omega) S (by omega) (dvd_refl _)
  have js := same j (large j (by omega))
  rw [hj] at js
  have z : a n ≡ 0 [MOD d] := by
    have eq : a n + a n ≡ a n + 0 [MOD d] := by
      rw [Nat.add_zero]
      exact ((same i (by unfold i; omega)).add (same (i+1) (by unfold i; omega))).trans js.symm
    exact Nat.ModEq.add_left_cancel' _ eq
  let x := 2*t*q+1
  have bx : B < x := by
    have := Nat.le_mul_of_pos_right (2*t) hq
    unfold x
    omega
  let k := t*S
  have dv : x ∣ a (i+k*p)+a (i+k*p+1) := by
    have hi : b ≤ i := by unfold i; omega
    rw [show i+k*p+1=i+1+k*p by omega, iter T i hi,iter T (i+1) (by omega)]
    refine ⟨S, ?_⟩
    unfold k x S
    ring
  obtain ⟨l,hl⟩ := hit g hq T (i+k*p) (by unfold i; omega) x (by omega) dv
  have h := (same l (large l (by omega))).symm.trans z
  rw [hl] at h
  have dd : d ∣ 2*t*q := ⟨2*(B+1)*q,by unfold t; ring⟩
  exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right dd).mp (Nat.modEq_zero_iff_dvd.mp h))

theorem unit (g : Greedy a s) {b p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (T : ∀ i ≥ b, a (i+p) = a i + q) (n : ℕ) (hn : b ≤ n) :
    ∃ i ≥ n, a i+1 = a (i+1) ∨ a (i+1)+1 = a i := by
  have e : ∃ i ≥ n, ¬ a i ≡ a (i+1) [MOD 2] := by
    by_contra! h
    have := primitive g hq T n 2 hn (by omega) h
    omega
  obtain ⟨i,hi,hpar⟩ := e
  let d := a i - a (i+1) + (a (i+1) - a i)
  unfold Nat.ModEq at hpar
  have hd : 0 < d := by unfold d; omega
  have odd : Nat.Coprime d 2 := Nat.coprime_two_right.mpr (by rw [Nat.odd_iff]; unfold d; omega)
  have base : a i ≡ a (i+1) [MOD d] := by
    rcases le_total (a i) (a (i+1)) with h | h
    · exact (Nat.modEq_iff_dvd' h).mpr (by simp [d,Nat.sub_eq_zero_of_le h])
    · exact ((Nat.modEq_iff_dvd' h).mpr (by simp [d,Nat.sub_eq_zero_of_le h])).symm
  have chain (j : ℕ) (hj : i ≤ j) : a j ≡ a (j+1) [MOD d] := by
    induction j, hj using Nat.le_induction with
    | base => exact base
    | succ j hj h =>
      rcases arithmetic g hp T j (by omega) with eh|eh|eh
      · apply Nat.ModEq.add_left_cancel' (a (j+1))
        rw [← eh,two_mul]
        exact (h.add h).symm
      · apply Nat.ModEq.add_left_cancel' (a j)
        rw [← eh,two_mul]
        exact h.add_right _
      · apply Nat.ModEq.cancel_left_of_coprime odd
        rw [eh,two_mul]
        exact h.symm.add_right _
  have := primitive g hq T i d (by omega) hd chain
  refine ⟨i,hi,?_⟩
  unfold d at this
  omega

theorem sides {x y z : ℕ} (u : x+1=y ∨ y+1=x)
    (h : 2*x=y+z ∨ 2*y=x+z ∨ 2*z=x+y) :
    2*x=y+z ∨ 2*y=x+z := by
  rcases h with e|e|e
  · exact Or.inl e
  · exact Or.inr e
  · rcases u with rfl|rfl <;> omega


/-- If the consecutive values move up twice by one, the AP rule cannot turn around. -/
theorem ladder (g : Greedy a s) {b p q : ℕ} (hp : 0 < p)
    (T : ∀ i ≥ b, a (i+p) = a i + q) {i : ℕ} (hi : b ≤ i)
    (u : a (i+1) = a i+1) (v : a (i+2) = a i+2) :
    ∀ k, a (i+k) = a i+k := by
  have P (k : ℕ) : a (i+k) = a i+k ∧ a (i+k+1) = a i+k+1 ∧ a (i+k+2) = a i+k+2 := by
    induction k with
    | zero => simp [u,v]
    | succ k ih =>
      have ap := arithmetic g hp T (i+k+1) (by omega)
      have ne := fresh g (show i+k < i+k+1+2 by omega)
      obtain ⟨ih₀,ih₁,ih₂⟩ := ih
      rw [show i+k+1+1=i+k+2 by omega] at ap
      have pair : a (i+k+1)+1 = a (i+k+2) ∨ a (i+k+2)+1 = a (i+k+1) := by omega
      have step := sides pair ap
      clear ap
      rw [show i + k.succ = i+k+1 by omega, show i+k+1+1=i+k+2 by omega]
      omega
  exact fun k => (P k).1

theorem noDown (g : Greedy a s) {b p q : ℕ} (hp : 0 < p)
    (T : ∀ i ≥ b, a (i+p) = a i + q) (i : ℕ) (hi : b ≤ i)
    (u : a (i+1)+1 = a i) (v : a (i+2)+2 = a i) : False := by
  have P (k : ℕ) : a (i+k)+k = a i ∧ a (i+k+1)+k+1 = a i ∧ a (i+k+2)+k+2 = a i := by
    induction k with
    | zero => simp [u,v]
    | succ k ih =>
      have ap := arithmetic g hp T (i+k+1) (by omega)
      have ne := fresh g (show i+k < i+k+1+2 by omega)
      obtain ⟨ih₀,ih₁,ih₂⟩ := ih
      rw [show i+k+1+1=i+k+2 by omega] at ap
      have pair : a (i+k+1)+1 = a (i+k+2) ∨ a (i+k+2)+1 = a (i+k+1) := by omega
      have step := sides pair ap
      clear ap
      rw [show i + k.succ = i+k+1 by omega, show i+k+1+1=i+k+2 by omega]
      omega
  have := (P (a i+1)).1
  omega

/-- All jumps on a translating tail are bounded by the largest in the first copy. -/
theorem bounded {b p q : ℕ} (hp : 0 < p)
    (T : ∀ i ≥ b, a (i+p) = a i + q) :
    ∃ B, ∀ i ≥ b, a i ≤ a (i+1)+B ∧ a (i+1) ≤ a i+B := by
  let B := (Finset.range (b+p+1)).sup a
  refine ⟨B,?_⟩
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    by_cases h : i < b+p
    · have h₀ : a i ≤ B := Finset.le_sup (f := a) (Finset.mem_range.mpr (by omega))
      have h₁ : a (i+1) ≤ B := Finset.le_sup (f := a) (Finset.mem_range.mpr (by omega))
      omega
    · have r := ih (i-p) (by omega) (by omega)
      have u := T (i-p) (by omega)
      have v := T (i-p+1) (by omega)
      rw [show i-p+p=i by omega] at u
      rw [show i-p+1+p=i+1 by omega] at v
      omega

/-- An increasing ray eventually reaches a record triple with all smaller odd numbers used. -/
theorem complete (g : Greedy a s) {b p q : ℕ} (hq : 0 < q)
    (T : ∀ i ≥ b, a (i+p) = a i + q) {i : ℕ} (hi : b ≤ i)
    (h : ∀ k, a (i+k) = a i+k) :
    ∃ j, (∀ l < j, a l < a j) ∧ a (j+1) = a j+1 ∧ a (j+2) = a j+2 ∧
      ∀ t < a j, Odd t → ∃ l < j, a l = t := by
  let B := (Finset.range i).sup a
  let j := i+(B+1)
  have he (l : ℕ) (hl : i ≤ l) : a l = a i + (l-i) := by
    simpa [Nat.add_sub_of_le hl] using h (l-i)
  have hj : i ≤ j := by unfold j; omega
  have ha : a j = a i+(B+1) := h (B+1)
  refine ⟨j,?_,?_,?_,?_⟩
  · intro l hl
    by_cases e : l < i
    · have : a l ≤ B := Finset.le_sup (f := a) (Finset.mem_range.mpr e)
      omega
    · have := he l (by omega)
      have := he j hj
      omega
  · have := he (j+1) (by omega)
    have := he j hj
    omega
  · have := he (j+2) (by omega)
    have := he j hj
    omega
  · rintro t ht ⟨r,rfl⟩
    let k := r*(2*a i+1)
    have dv : 2*r+1 ∣ a (i+k)+a (i+k+1) := by
      rw [h k, Nat.add_assoc i k 1,h (k+1)]
      exact ⟨2*a i+1,by unfold k; ring⟩
    obtain ⟨l,hl⟩ := hit g hq T (i+k) (by omega) (2*r+1) (by omega) dv
    refine ⟨l,?_,hl⟩
    by_contra! e
    have := he l (by omega)
    have := he j hj
    omega


/-- A finite forbidden prefix. A run of three consecutive increasing values
above all earlier values must still be missing some smaller odd number. -/
def H1 : Prop :=
  ∀ s : ℕ, 0 < s → s ∉ ({1,2,3,4,6,9} : Finset ℕ) →
    ∀ a : ℕ → ℕ, Greedy a s → ∀ i : ℕ, (∀ l < i, a l < a i) →
      a (i+1) = a i+1 → a (i+2) = a i+2 →
      ∃ t < a i, Odd t ∧ ∀ l < i, a l ≠ t

/-- Starting at a crossed block in ascending order, the path must
eventually leave the arithmetic progression rule or exceed any fixed jump bound. -/
def H2 : Prop :=
  ∀ s : ℕ, 0 < s → s ∉ ({1,2,3,4,6,9} : Finset ℕ) →
    ∀ a : ℕ → ℕ, Greedy a s → ∀ i x : ℕ,
    a i = x → a (i+1) = x+2 → a (i+2) = x+1 → a (i+3) = x+3 →
    ∀ B : ℕ, ∃ j ≥ i,
      a j > a (j+1)+B ∨ a (j+1) > a j+B ∨
      (2*a j ≠ a (j+1)+a (j+2) ∧ 2*a (j+1) ≠ a j+a (j+2) ∧ 2*a (j+2) ≠ a j+a (j+1))

/-- The escape assertion for the reversed block. -/
def H3 : Prop :=
  ∀ s : ℕ, 0 < s → s ∉ ({1,2,3,4,6,9} : Finset ℕ) →
    ∀ a : ℕ → ℕ, Greedy a s → ∀ i x : ℕ,
    a i = x+3 → a (i+1) = x+1 → a (i+2) = x+2 → a (i+3) = x →
    ∀ B : ℕ, ∃ j ≥ i,
      a j > a (j+1)+B ∨ a (j+1) > a j+B ∨
      (2*a j ≠ a (j+1)+a (j+2) ∧ 2*a (j+1) ≠ a j+a (j+2) ∧ 2*a (j+2) ≠ a j+a (j+1))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a281409_c2.main := by
  intro h₁ h₂ h₃ s hs he
  obtain ⟨a,g⟩ := construct s hs
  refine ⟨a,g,?_⟩
  rintro ⟨b,p,q,hp,T⟩
  have hq : 0 < q := by
    have := fresh g (show b < b+p by omega)
    rw [T b (le_refl b)] at this
    omega
  obtain ⟨B,hB⟩ := bounded hp T
  obtain ⟨j,hj,hunit⟩ := unit g hp hq T (b+1) (by omega)
  cases j with
  | zero => omega
  | succ i =>
    have hi : b ≤ i := by omega
    have l := arithmetic g hp T i hi
    have r := arithmetic g hp T (i+1) (by omega)
    have ne := fresh g (show i < i+3 by omega)
    have escape : ¬ ∃ j ≥ i,
        a j > a (j+1)+B ∨ a (j+1) > a j+B ∨
        (2*a j ≠ a (j+1)+a (j+2) ∧ 2*a (j+1) ≠ a j+a (j+2) ∧ 2*a (j+2) ≠ a j+a (j+1)) := by
      rintro ⟨j,hj,e⟩
      have := hB j (by omega)
      have := arithmetic g hp T j (by omega)
      omega
    have pair : a (i+1)+1 = a (i+2) ∨ a (i+2)+1 = a (i+1) := hunit
    rw [show i+1+1=i+2 by omega, show i+1+2=i+3 by omega] at r
    have right := sides pair r
    have left : 2*a (i+1) = a (i+2)+a i ∨ 2*a (i+2) = a (i+1)+a i :=
      sides pair (by omega)
    clear l r
    clear hunit
    rcases pair with up|down
    · by_cases c : a (i+3) = a (i+1)+2
      · have ray := ladder g hp T (i := i+1) (by omega) up.symm c
        obtain ⟨j,hj,hj₁,hj₂,odd⟩ := complete g hq T (by omega) ray
        obtain ⟨t,ht,ht',miss⟩ := h₁ s hs he a g j hj hj₁ hj₂
        obtain ⟨k,hk,hkt⟩ := odd t ht ht'
        exact miss k hk hkt
      · exact escape (h₃ s hs he a g i (a (i+3)) (by omega) (by omega) (by omega) rfl B)
    · have hnot : a (i+3)+2 ≠ a (i+1) :=
        fun e => noDown g hp T (i+1) (by omega) down e
      exact escape (h₂ s hs he a g i (a i) rfl (by omega) (by omega) (by omega) B)
end OMA.R_oeis_a281409_c2_R1
