import OMAReductions.R_mo_490824_R1

/-!
# A gap criterion on factorizations in the free Burnside group

Source: MathOverflow 490824, step H2 of #419531 by @MonMothma1ABY
Credit: @kumagi

An obstruction to long geodesics near a chain forces many separated
prefixes of nearly shortest words for a single element. Crucially the
prefix lengths, the element and the reference prefix are all fixed
across scales. The extraction itself only needs a geodesic metric.
-/

namespace OMA.R_mo_490824_R1_H2_R1

open OMA.S_mo_490824
open scoped Pointwise Classical

/-- The remaining group question. In a single slice of nearly shortest
factorizations at least one of the indicated annuli is empty. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Odd n →
    let A : Finset (BurnsideGroup n) :=
      {1, PresentedGroup.of (0 : Fin 2), PresentedGroup.of (1 : Fin 2),
        (PresentedGroup.of (0 : Fin 2))⁻¹, (PresentedGroup.of (1 : Fin 2))⁻¹}
    ∃ k h b : ℕ, 0 < k ∧ 0 < h ∧ ∀ r : ℕ, b ≤ r →
      let R := 512^k*h*r
      ∀ g : BurnsideGroup n, g ∉ A^(R-r) → ∀ i ≤ R,
        ∀ u ∈ A^i, u⁻¹*g ∈ A^(R-i) →
          ∃ t < k, ∀ v ∈ A^i, v⁻¹*g ∈ A^(R-i) →
            u⁻¹*v ∈ A^(4*(512^t*h*r)) ∨ u⁻¹*v ∉ A^(1024*(512^t*h*r))

/-- Universal metric dichotomy. This step is proved below. -/
def H2 : Prop :=
  ∀ (X : Type) (d : X → X → ℕ), (∀ x, d x x = 0) → (∀ x y, d x y = d y x) →
  (∀ x y z, d x z ≤ d x y + d y z) →
  (∀ x y, ∃ p : ℕ → X, p 0 = x ∧ p (d x y) = y ∧
    ∀ i < d x y, d (p i) (p (i+1)) ≤ 1) →
  let good (x : ℕ → X) (L r : ℕ) :=
    ∃ s ≥ r, ∃ m ≥ 64*s, ∃ p : ℕ → X,
      (∀ i < m, d (p i) (p (i+1)) ≤ 1) ∧ d (p 0) (p m) = m ∧
      ∀ i ≤ m, ∃ j ≤ L, d (p i) (x j) ≤ s
  ∀ k h r : ℕ, 0 < h → 0 < r →
    let L := 512^k*h
    ∀ x : ℕ → X, (∀ i < L, d (x i) (x (i+1)) ≤ r) → L*r < d (x 0) (x L) + r →
      good x L r ∨ ∃ j ≤ L, ∀ t < k, ∃ y : X,
        d (x 0) y ≤ j*r ∧ d y (x L) ≤ (L-j)*r ∧
        4*(512^t*h*r) < d (x j) y ∧ d (x j) y ≤ 1024*(512^t*h*r)

theorem travel {X : Type} (d : X → X → ℕ) (zero : ∀ x, d x x = 0)
    (tri : ∀ x y z, d x z ≤ d x y + d y z) {x : ℕ → X} {L r : ℕ}
    (step : ∀ i < L, d (x i) (x (i+1)) ≤ r) {a b : ℕ} (ha : a ≤ b) (hb : b ≤ L) :
    d (x a) (x b) ≤ (b-a)*r := by
  induction b, ha using Nat.le_induction with
  | base => simp [zero]
  | succ b ab ih =>
    rw [Nat.succ_sub ab, Nat.succ_mul]
    exact (tri _ (x b) _).trans (Nat.add_le_add (ih (by omega)) (step b hb))

variable {X : Type} (d : X → X → ℕ) (zero : ∀ x, d x x = 0)
  (sym : ∀ x y, d x y = d y x) (tri : ∀ x y z, d x z ≤ d x y + d y z)
  (geo : ∀ x y, ∃ p : ℕ → X, p 0 = x ∧ p (d x y) = y ∧
    ∀ i < d x y, d (p i) (p (i+1)) ≤ 1)

include zero tri in
private lemma subchain {L r : ℕ} {x : ℕ → X}
    (step : ∀ i < L, d (x i) (x (i+1)) ≤ r) (loss : L*r < d (x 0) (x L) + r)
    {a b : ℕ} (ha : a ≤ b) (hb : b ≤ L) :
    (b-a)*r < d (x a) (x b) + r := by
  have u := travel d zero tri step (Nat.zero_le a) (ha.trans hb)
  have v := travel d zero tri step hb le_rfl
  have t := tri (x 0) (x a) (x L)
  have s := tri (x a) (x b) (x L)
  rw [Nat.sub_zero] at u
  have eq : a*r+(b-a)*r+(L-b)*r = L*r := by
    rw [← Nat.add_mul,← Nat.add_mul];congr 1;omega
  omega

include zero sym tri in
private lemma along {p : ℕ → X} {m i j : ℕ}
    (step : ∀ t < m, d (p t) (p (t+1)) ≤ 1) (hi : i ≤ m) (hj : j ≤ m) :
    d (p i) (p j) ≤ i-j+(j-i) := by
  rcases le_total i j with e | e
  · simpa only [Nat.sub_eq_zero_of_le e,zero_add,mul_one] using travel d zero tri step e hj
  · rw [sym]
    simpa only [Nat.sub_eq_zero_of_le e,add_zero,mul_one] using travel d zero tri step e hi

include zero sym tri geo in
private lemma detour {L r : ℕ} (hr : 0 < r) {x : ℕ → X}
    (step : ∀ i < L, d (x i) (x (i+1)) ≤ r) (loss : L*r < d (x 0) (x L) + r)
    {a l : ℕ} (hl : 0 < l) (room : a+512*l ≤ L) :
  let good (x : ℕ → X) (L r : ℕ) :=
    ∃ s ≥ r, ∃ m ≥ 64*s, ∃ p : ℕ → X,
      (∀ i < m, d (p i) (p (i+1)) ≤ 1) ∧ d (p 0) (p m) = m ∧
      ∀ i ≤ m, ∃ j ≤ L, d (p i) (x j) ≤ s
  ¬ good x L r → ∃ c : ℕ, a ≤ c ∧ c+l ≤ a+512*l ∧
    ∀ j : ℕ, c ≤ j → j ≤ c+l → ∃ y : X,
      d (x 0) y ≤ j*r ∧ d y (x L) ≤ (L-j)*r ∧
      4*(l*r) < d (x j) y ∧ d (x j) y ≤ 1024*(l*r) := by
  intro good no
  let b := a+512*l
  let m := d (x a) (x b)
  have ab : a ≤ b := by unfold b; omega
  have bm : b ≤ L := room
  have lr : r ≤ l*r := Nat.le_mul_of_pos_left _ hl
  have upper : m ≤ 512*(l*r) := by
    simpa only [b,Nat.add_sub_cancel_left,Nat.mul_assoc] using travel d zero tri step ab bm
  have lower : 512*(l*r) < m+r := by
    simpa only [b,Nat.add_sub_cancel_left,Nat.mul_assoc] using subchain d zero tri step loss ab bm
  obtain ⟨p,pa,pb,walk⟩ := geo (x a) (x b)
  change p m = _ at pb
  change ∀ i < m, d (p i) (p (i+1)) ≤ 1 at walk
  have far : ¬ ∀ u ≤ m, ∃ i ≤ L, d (p u) (x i) ≤ 7*(l*r) :=
    fun near => no ⟨7*(l*r),by omega,m,by omega,p,walk,by rw [pa,pb],near⟩
  push Not at far
  obtain ⟨u,um,away⟩ := far
  have right := away b bm
  have tail := along d zero sym tri walk um (le_refl m)
  rw [pb] at tail
  let c := a + u/r
  have ac : a ≤ c := Nat.le_add_right ..
  have qr : u/r*r ≤ u := Nat.div_mul_le_self _ _
  have qu : u < u/r*r + r := by
    have := Nat.mod_lt u hr
    have := Nat.mod_add_div u r
    rw [Nat.mul_comm r] at this
    omega
  have cb : c+l ≤ b := by
    have : (u/r+l)*r ≤ (512*l)*r := by rw [Nat.add_mul,Nat.mul_assoc];omega
    have := Nat.le_of_mul_le_mul_right this hr
    unfold c b
    omega
  refine ⟨c,ac,cb,?_⟩
  intro j cj jc
  have aj := ac.trans cj
  have jb := jc.trans cb
  let v := (j-a)*r
  have lo : u/r*r ≤ v := Nat.mul_le_mul_right r (by unfold c at cj; omega)
  have hi : v ≤ u/r*r+l*r := by
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right r (by unfold c at jc;omega)
  have vm : v ≤ m := by omega
  have ap := along d zero sym tri walk (Nat.zero_le m) vm
  have bp := along d zero sym tri walk vm (le_refl m)
  rw [pa] at ap
  rw [pb] at bp
  have up := along d zero sym tri walk um vm
  have close : d (x a) (x j) ≤ v := travel d zero tri step aj (jb.trans bm)
  refine ⟨p v,?_,?_,?_,?_⟩
  · have t := tri (x 0) (x a) (p v)
    have s := travel d zero tri step (Nat.zero_le a) (ab.trans bm)
    rw [Nat.sub_zero] at s
    have e : a*r+v = j*r := by unfold v;rw [← Nat.add_mul];congr 1;omega
    omega
  · have t := tri (p v) (x b) (x L)
    have s := travel d zero tri step bm le_rfl
    have e : (L-j)*r+v = (L-b)*r+512*(l*r) := by
      unfold v
      rw [← Nat.mul_assoc,← Nat.add_mul,← Nat.add_mul]
      congr 1
      unfold b at *
      omega
    omega
  · have t := tri (p u) (p v) (x j)
    rw [sym (p v)] at t
    have e := away j (jb.trans bm)
    omega
  · have t := tri (x j) (x a) (p v)
    rw [sym (x j) (x a)] at t
    omega

/-- The same split works simultaneously for all scales. At each stage
we keep a whole block of admissible indices for the smaller scales. -/
theorem extraction : H2 := by
  intro X d zero sym tri geo good k h r hh hr L x step loss
  by_cases ready : good x L r
  · exact Or.inl ready
  right
  let hit (j t : ℕ) := ∃ y : X,
    d (x 0) y ≤ j*r ∧ d y (x L) ≤ (L-j)*r ∧
    4*(512^t*h*r) < d (x j) y ∧ d (x j) y ≤ 1024*(512^t*h*r)
  have nest (q a : ℕ) (room : a + 512^q*h ≤ L) :
      ∃ j : ℕ, a ≤ j ∧ j ≤ a + 512^q*h ∧ ∀ t < q, hit j t := by
    induction q generalizing a with
    | zero => exact ⟨a,le_rfl,Nat.le_add_right _ _,by simp⟩
    | succ q ih =>
      rw [pow_succ',Nat.mul_assoc] at room ⊢
      obtain ⟨c,ac,cb,out⟩ := detour d zero sym tri geo hr step loss
        (by positivity : 0 < 512^q*h) room ready
      obtain ⟨j,cj,jb,inside⟩ := ih c (cb.trans room)
      refine ⟨j,ac.trans cj,jb.trans cb,fun t ht => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with u | rfl
      · exact inside t u
      · exact out j cj jb
  obtain ⟨j,_,hj,all⟩ := nest k 0 (by simp [L])
  rw [zero_add] at hj
  exact ⟨j,hj,all⟩

/-- In a group, the obstruction has a common product g and a
common split i. All conditions use only finite word balls. -/
theorem prefix_obstruction {G : Type} [Group G] (A : Finset G) (d : G → G → ℕ)
    (hb : ∀ u v r, d u v ≤ r ↔ u⁻¹*v ∈ A^r)
    (symm : ∀ u v, d u v = d v u)
    (triangle : ∀ u v w, d u w ≤ d u v + d v w)
    (ex : H2) (k h r : ℕ) (hh : 0 < h) (hr : 0 < r) :
  let L := 512^k*h
  let R := L*r
  let good (x : ℕ → G) (L r : ℕ) :=
    ∃ s ≥ r, ∃ m ≥ 64*s, ∃ p : ℕ → G,
      (∀ i < m, d (p i) (p (i+1)) ≤ 1) ∧ d (p 0) (p m) = m ∧
      ∀ i ≤ m, ∃ j ≤ L, d (p i) (x j) ≤ s
  ∀ x : ℕ → G, (∀ i < L, d (x i) (x (i+1)) ≤ r) →
    R < d (x 0) (x L) + r → ¬ good x L r →
    ∃ g : G, g ∉ A^(R-r) ∧ ∃ i ≤ R, ∃ u ∈ A^i, u⁻¹*g ∈ A^(R-i) ∧
      ∀ t < k, ∃ v ∈ A^i, v⁻¹*g ∈ A^(R-i) ∧
        u⁻¹*v ∉ A^(4*(512^t*h*r)) ∧ u⁻¹*v ∈ A^(1024*(512^t*h*r)) := by
  intro L R good x step loss no
  have zero (z : G) : d z z = 0 := Nat.eq_zero_of_le_zero ((hb z z 0).mpr (by simp))
  have geo := fun (u v : G) => OMA.R_mo_490824_R1.word_path A d hb u v (d u v) le_rfl
  obtain ⟨j,hj,all⟩ := (ex G d zero symm triangle geo k h r hh hr x step loss).resolve_left no
  let T (z : G) := (x 0)⁻¹*z
  have cancel (z w : G) : (T z)⁻¹*T w = z⁻¹*w := by simp [T,mul_assoc]
  have big : r ≤ R := Nat.le_mul_of_pos_left _ (by unfold L; positivity)
  have eq : R-j*r = (L-j)*r := (Nat.sub_mul _ _ _).symm
  refine ⟨T (x L),?_,j*r,Nat.mul_le_mul_right r hj,T (x j),?_,?_,?_⟩
  · exact fun bad => by have := (hb _ _ _).mpr bad; omega
  · apply (hb _ _ _).mp
    simpa using travel d zero triangle step (Nat.zero_le j) hj
  · rw [cancel,eq]
    exact (hb _ _ _).mp (travel d zero triangle step hj le_rfl)
  · intro t ht
    obtain ⟨y,hp,hs,lo,hi⟩ := all t ht
    refine ⟨T y,(hb _ _ _).mp hp,?_,?_,?_⟩
    · rw [cancel,eq]
      exact (hb _ _ _).mp hs
    · rw [cancel,← hb]
      exact lo.not_ge
    · rw [cancel]
      exact (hb _ _ _).mp hi

/-- A point in each shell together with the centre gives a separated
family. There is no compactness or bounded valence requirement. -/
theorem shell_packing {X : Type} (d : X → X → ℕ)
    (sym : ∀ x y, d x y = d y x) (tri : ∀ x y z, d x z ≤ d x y + d y z)
    (P : X → Prop) (u : X) (hu : P u) (k q : ℕ)
    (shells : ∀ t < k, ∃ v, P v ∧ 4*(512^t*q) < d u v ∧ d u v ≤ 1024*(512^t*q)) :
    ∃ f : Fin (k+1) → X, (∀ a, P (f a)) ∧ ∀ a b, a ≠ b → 4*q < d (f a) (f b) := by
  choose v hv using fun i : Fin k => shells i.val i.isLt
  have base (i : Fin k) : q ≤ 512^i.val*q := Nat.le_mul_of_pos_left _ (by positivity)
  have separate (i j : Fin k) (ij : i < j) : 4*q < d (v i) (v j) := by
    have hi := (hv i).2.2
    have hj := (hv j).2.1
    have gap := Nat.mul_le_mul_right q (Nat.pow_le_pow_right
      (show 0 < 512 by decide) (show i.val+1 ≤ j.val from ij))
    rw [pow_succ',Nat.mul_assoc] at gap
    have := tri u (v i) (v j)
    have := base i
    omega
  let f : Fin (k+1) → X := Fin.cons (α := fun _ => X) u v
  have distinct (i j : Fin (k+1)) (e : i < j) : 4*q < d (f i) (f j) := by
    cases j using Fin.cases with
    | zero => exact False.elim (not_lt_of_ge (Fin.zero_le i) e)
    | succ j =>
      cases i using Fin.cases with
      | zero =>
        have := (hv j).2.1
        have := base j
        simpa [f] using (show 4*q < d u (v j) by omega)
      | succ i => simpa [f] using separate i j (Fin.succ_lt_succ_iff.mp e)
  refine ⟨f,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => simpa [f] using hu
    | succ i => simpa [f] using (hv i).1
  · intro a b ne
    rcases lt_or_gt_of_ne ne with e|e
    · exact distinct a b e
    · rw [sym]
      exact distinct b a e

/-- Consequence of failure. For unbounded exponents, at each such
exponent there would have to be arbitrarily large finite packings at
a single word split. Once the size k+1 is fixed the relative separation
is independent of both the precision C and the minimum length B. -/
theorem crowded (failure : ¬ H1) (N : ℕ) :
  ∃ n ≥ N, Odd n ∧
    let A : Finset (BurnsideGroup n) :=
      {1, PresentedGroup.of (0 : Fin 2), PresentedGroup.of (1 : Fin 2),
        (PresentedGroup.of (0 : Fin 2))⁻¹, (PresentedGroup.of (1 : Fin 2))⁻¹}
    let d := fun x y : BurnsideGroup n => sInf {i : ℕ | x⁻¹*y ∈ A^i}
    ∀ k C B : ℕ, 0 < k →
      ∃ R > B, ∃ g : BurnsideGroup n, ∃ i ≤ R, ∃ f : Fin (k+1) → BurnsideGroup n,
        C*(R-d 1 g) < R ∧
        (∀ a, f a ∈ A^i ∧ (f a)⁻¹*g ∈ A^(R-i)) ∧
        ∀ a b, a ≠ b → 4*R < 512^k * d (f a) (f b) := by
  simp only [H1] at failure
  push Not at failure
  obtain ⟨n,hn,odd,fail⟩ := failure N
  refine ⟨n,hn,odd,?_⟩
  intro A d k C B hk
  have inv : ∀ u ∈ A, u⁻¹ ∈ A := by
    intro u hu
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl <;> simp [A]
  obtain ⟨hb,hs,ht⟩ := OMA.R_mo_490824_R1.word_facts A (by simp [A]) inv
    (OMA.R_mo_490824_R1.genA n)
  let h := C+1
  obtain ⟨r,br,g,lg,i,hi,u,hu,ug,shells⟩ := fail k h (B+1) hk (by unfold h;omega)
  let R := 512^k*h*r
  let P (v : BurnsideGroup n) := v ∈ A^i ∧ v⁻¹*g ∈ A^(R-i)
  have balls (t : ℕ) (tk : t < k) :
      ∃ v, P v ∧ 4*(512^t*(h*r)) < d u v ∧ d u v ≤ 1024*(512^t*(h*r)) := by
    obtain ⟨v,hv,vg,lo,up⟩ := shells t tk
    rw [← Nat.mul_assoc (512^t) h r]
    exact ⟨v,⟨hv,vg⟩,lt_of_not_ge (fun e => lo ((hb _ _ _).mp e)),(hb _ _ _).mpr up⟩
  obtain ⟨f,ok,sep⟩ := shell_packing d hs ht P u ⟨hu,ug⟩ k (h*r) balls
  have wide : h*r ≤ R := by
    unfold R
    rw [Nat.mul_assoc]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have len : R-r < d 1 g := by
    apply lt_of_not_ge
    intro e
    have := (hb _ _ _).mp e
    simp only [inv_one,one_mul] at this
    exact lg this
  rw [show h*r = C*r + r by unfold h;rw [Nat.succ_mul]] at wide
  refine ⟨R,by omega,g,i,hi,f,?_,ok,?_⟩
  · have := Nat.mul_le_mul_left C (show R-d 1 g ≤ r by omega)
    omega
  · intro a b ne
    calc
      4*R = 512^k*(4*(h*r)) := by unfold R;ring
      _ < _ := Nat.mul_lt_mul_of_pos_left (sep a b ne) (by positivity)

/-- The gap even suffices without assuming a chord point is far away. -/
theorem shadow (gap : H1) (ex : H2) :
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Odd n →
    let A : Finset (BurnsideGroup n) :=
      {1, PresentedGroup.of (0 : Fin 2), PresentedGroup.of (1 : Fin 2),
        (PresentedGroup.of (0 : Fin 2))⁻¹, (PresentedGroup.of (1 : Fin 2))⁻¹}
    let d := fun x y : BurnsideGroup n => sInf {i : ℕ | x⁻¹*y ∈ A^i}
    ∃ K b : ℕ, 64 ≤ K ∧
    ∀ r : ℕ, b ≤ r → ∀ x : ℕ → BurnsideGroup n,
      (∀ i < K+1, d (x i) (x (i+1)) ≤ r) → K*r < d (x 0) (x (K+1)) →
      ∃ s ≥ r, ∃ m ≥ 64*s, ∃ p : ℕ → BurnsideGroup n,
        (∀ i < m, d (p i) (p (i+1)) ≤ 1) ∧ d (p 0) (p m) = m ∧
        ∀ i ≤ m, ∃ j ≤ K+1, d (p i) (x j) ≤ s := by
  obtain ⟨N,hn⟩ := gap
  refine ⟨N,?_⟩
  intro n nN odd A d
  obtain ⟨k,h,b,hk,hh,holes⟩ := hn n nN odd
  have inv : ∀ u ∈ A, u⁻¹ ∈ A := by
    intro u hu
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl <;> simp [A]
  obtain ⟨hb,hs,ht⟩ := OMA.R_mo_490824_R1.word_facts A (by simp [A]) inv
    (OMA.R_mo_490824_R1.genA n)
  let L := 512^k*h
  have large : 512 ≤ L := by
    have le := Nat.pow_le_pow_right (show 0 < 512 by decide) (show 1 ≤ k from hk)
    rw [pow_one] at le
    exact le.trans (Nat.le_mul_of_pos_right _ hh)
  refine ⟨L-1,b+1,by omega,?_⟩
  rw [Nat.sub_add_cancel (show 1 ≤ L by omega)]
  intro r br x step span
  have loss : L*r < d (x 0) (x L)+r := by
    have e : (L-1)*r + r = L*r := by
      rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
    omega
  by_contra no
  obtain ⟨g,lg,i,hi,u,hu,ug,scales⟩ :=
    prefix_obstruction A d hb hs ht ex k h r hh (by omega) x step loss no
  obtain ⟨t,tk,missing⟩ := holes r (by omega) g lg i hi u hu ug
  obtain ⟨v,hv,vg,lt,le⟩ := scales t tk
  exact (missing v hv vg).elim lt (fun stop => stop le)

theorem main : H1 → H2 → OMA.R_mo_490824_R1.H2 := by
  intro gap ex
  obtain ⟨N,hN⟩ := shadow gap ex
  refine ⟨N,?_⟩
  intro n hn odd
  obtain ⟨K,b,hK,run⟩ := hN n hn odd
  exact ⟨K,b,hK,fun r br x step span _ => run r br x step span⟩

/-- Any counterexample to the parent step has the packing
obstruction, without any unproved geometric assumptions. -/
theorem necessary (failure : ¬ OMA.R_mo_490824_R1.H2) (N : ℕ) :
  ∃ n ≥ N, Odd n ∧
    let A : Finset (BurnsideGroup n) :=
      {1, PresentedGroup.of (0 : Fin 2), PresentedGroup.of (1 : Fin 2),
        (PresentedGroup.of (0 : Fin 2))⁻¹, (PresentedGroup.of (1 : Fin 2))⁻¹}
    let d := fun x y : BurnsideGroup n => sInf {i : ℕ | x⁻¹*y ∈ A^i}
    ∀ k C B : ℕ, 0 < k →
      ∃ R > B, ∃ g : BurnsideGroup n, ∃ i ≤ R, ∃ f : Fin (k+1) → BurnsideGroup n,
        C*(R-d 1 g) < R ∧
        (∀ a, f a ∈ A^i ∧ (f a)⁻¹*g ∈ A^(R-i)) ∧
        ∀ a b, a ≠ b → 4*R < 512^k * d (f a) (f b) :=
  crowded (fun gap => failure (main gap extraction)) N

end OMA.R_mo_490824_R1_H2_R1
