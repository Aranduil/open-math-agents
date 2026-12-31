import OMAStatements.S_oeis_a358337
import Mathlib

namespace OMA.R_oeis_a358337_R2
-- Reduction oeis-a358337.R2
-- Alternating displacements and affine separation at north-west corners.

open OMA.S_oeis_a358337 Finset

-- Adapted from @qadmium, changing the corner and generalizing finite separation to sites.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/009e047ce169759d48afe90db47e73e2d51f3fdf/reductions/oeis-a358337.R1.H2.R1.H2.R1.lean#L10-L432 (via LTS Wiki)
set_option maxHeartbeats 2000000 in
private theorem grid_facts :
    Function.Bijective spiralCell ∧
    (∀ n r : ℕ, n < (2*r+1)^2 ↔ |(spiralCell n).1| ≤ r ∧ |(spiralCell n).2| ≤ r) ∧
    ∀ r : ℕ, 0 < r →
      spiralCell ((2*r-1)^2+(4*r-1)) = (-(r:ℤ),(r:ℤ)) ∧
      ∀ i < (2*r-1)^2+(4*r-1), -(spiralCell i).1+(spiralCell i).2 < 2*(r:ℤ) := by
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L7-L11 (via LTS Wiki)
  let border (r k : ℤ) : ℤ × ℤ :=
    if k < 2*r then (r,1-r+k)
    else if k < 4*r then (3*r-1-k,r)
    else if k < 6*r then (-r,5*r-1-k)
    else (1-7*r+k,-r)

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L13-L13 (via LTS Wiki)
  let radius (u : ℤ × ℤ) : ℤ := max (max u.1 (-u.1)) (max u.2 (-u.2))

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L15-L19 (via LTS Wiki)
  let offset (u : ℤ × ℤ) (r : ℤ) : ℤ :=
    if u.1=r ∧ -r<u.2 then u.2+r-1
    else if u.2=r then 3*r-1-u.1
    else if u.1 = -r then 5*r-1-u.2
    else u.1+7*r-1

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L21-L24 (via LTS Wiki)
  have border_parameters {r k : ℤ} (hr : 0<r) (h0 : 0≤k) (hk : k<8*r) :
      radius (border r k)=r ∧ offset (border r k) r=k := by
    unfold border
    split_ifs <;> simp only [radius,offset] <;> constructor <;> (try split_ifs) <;> (try simp only [true_and] at *) <;> omega

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L26-L42 (via LTS Wiki)
  have recover_vertex (u : ℤ × ℤ) (hu : u≠(0,0)) :
      let r := radius u
      let k := offset u r
      0<r ∧ 0≤k ∧ k<8*r ∧ border r k=u := by
    obtain ⟨x,y⟩ := u
    let r := radius (x,y)
    change 0<r ∧ 0≤offset (x,y) r ∧ offset (x,y) r<8*r ∧ border r (offset (x,y) r)=(x,y)
    have hxy : x≠0 ∨ y≠0 := by
      by_contra! h
      exact hu (Prod.ext h.1 h.2)
    have hside : (-r≤x ∧ x≤r ∧ -r≤y ∧ y≤r) ∧
        (x=r ∨ x= -r ∨ y=r ∨ y= -r) := by
      simp only [r,radius]
      omega
    have hr : 0<r := by omega
    simp only [offset]
    split_ifs <;> simp only [border] <;> (try split_ifs) <;> simp only [Prod.mk.injEq] <;> omega

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L44-L55 (via LTS Wiki)
  have index_bounds {n : ℕ} (hn : n≠0) :
      let r := spiralRadius n
      0<r ∧ (2*r-1)^2≤n ∧ n<(2*r+1)^2 := by
    let s := n.sqrt
    let r := spiralRadius n
    have lo := Nat.sqrt_le' n
    have hi := Nat.lt_succ_sqrt' n
    have hs : 0<s := Nat.sqrt_pos.mpr (by omega)
    have hlow : 2*r-1 ≤ s := by dsimp [r,spiralRadius,s]; omega
    have hupp : s+1 ≤ 2*r+1 := by dsimp [r,spiralRadius,s]; omega
    exact ⟨by dsimp [r,spiralRadius,s] at *;omega, (Nat.pow_le_pow_left hlow 2).trans lo,
      hi.trans_le (Nat.pow_le_pow_left hupp 2)⟩

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L57-L61 (via LTS Wiki)
  have shell_size (r : ℕ) (hr : 0<r) : (2*r+1)^2=(2*r-1)^2+8*r := by
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r≠0)
    rw [show 2*s.succ-1=2*s+1 by omega]
    simp only [Nat.succ_eq_add_one]
    ring

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L63-L68 (via LTS Wiki)
  have shell_radius (r k : ℕ) (hr : 0<r) (hk : k<8*r) :
      spiralRadius ((2*r-1)^2+k)=r := by
    have lo : 2*r-1 ≤ Nat.sqrt ((2*r-1)^2+k) := Nat.le_sqrt'.2 (by omega)
    have hi : Nat.sqrt ((2*r-1)^2+k) < 2*r+1 := Nat.sqrt_lt'.2 (by rw [shell_size r hr]; omega)
    unfold spiralRadius
    omega

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L70-L76 (via LTS Wiki)
  have shell_at (r k : ℕ) (hr : 0<r) (hk : k<8*r) :
      spiralCell ((2*r-1)^2+k)=border r k := by
    have ht : 0 < (2*r-1)^2 := pow_pos (by omega) 2
    simp only [spiralCell,show (2*r-1)^2+k≠0 by omega,if_false,shell_radius r k hr hk,
      Nat.add_sub_cancel_left]
    unfold border
    split_ifs <;> first | rfl | exfalso; omega

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L78-L86 (via LTS Wiki)
  have parameters (n : ℕ) (hn : n≠0) :
      ∃ r k : ℕ, 0<r ∧ k<8*r ∧ n=(2*r-1)^2+k := by
    obtain ⟨hr,hl,hu⟩ := index_bounds hn
    let r := spiralRadius n
    change (2*r-1)^2≤n at hl
    refine ⟨r,n-(2*r-1)^2,hr,?_,by omega⟩
    change n<(2*r+1)^2 at hu
    rw [shell_size r hr] at hu
    omega

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L88-L128 (via LTS Wiki)
  have spiral_bijective : Function.Bijective spiralCell := by
    constructor
    · intro m n he
      by_cases hm : m=0
      · subst m
        by_contra hn
        obtain ⟨r,k,hr,hk,rfl⟩ := parameters n (by omega)
        rw [shell_at r k hr hk] at he
        have h := (border_parameters (r:=(r:ℤ)) (k:=(k:ℤ)) (by omega) (by omega) (by omega)).1
        rw [←he] at h
        change 0=(r:ℤ) at h
        omega
      by_cases hn : n=0
      · subst n
        obtain ⟨r,k,hr,hk,rfl⟩ := parameters m hm
        rw [shell_at r k hr hk] at he
        have h := (border_parameters (r:=(r:ℤ)) (k:=(k:ℤ)) (by omega) (by omega) (by omega)).1
        rw [he] at h
        change 0=(r:ℤ) at h
        omega
      obtain ⟨r,k,hr,hk,rfl⟩ := parameters m hm
      obtain ⟨s,l,hs,hl,rfl⟩ := parameters n hn
      rw [shell_at r k hr hk,shell_at s l hs hl] at he
      obtain ⟨hR,hK⟩ := border_parameters (r:=(r:ℤ)) (k:=(k:ℤ)) (by omega) (by omega) (by omega)
      obtain ⟨hS,hL⟩ := border_parameters (r:=(s:ℤ)) (k:=(l:ℤ)) (by omega) (by omega) (by omega)
      rw [he, hS] at hR
      have eqrs : r=s := by omega
      subst s
      rw [he,hL] at hK
      have eqkl : k=l := by omega
      subst l
      rfl
    · intro u
      by_cases hu : u=(0,0)
      · exact ⟨0,by simp [spiralCell,hu]⟩
      obtain ⟨hr,hk,hupp,hrecover⟩ := recover_vertex u hu
      let r := (radius u).toNat
      let k := (offset u (radius u)).toNat
      have hcr : (r:ℤ)=radius u := Int.toNat_of_nonneg (by omega)
      have hck : (k:ℤ)=offset u (radius u) := Int.toNat_of_nonneg hk
      exact ⟨(2*r-1)^2+k,by rw [shell_at r k (by omega) (by omega),hcr,hck]; exact hrecover⟩

  have sq (n r : ℕ) : n < (2*r+1)^2 ↔ |(spiralCell n).1| ≤ r ∧ |(spiralCell n).2| ≤ r := by
    by_cases hz : n=0
    · subst n; simp [spiralCell]
    obtain ⟨s,k,hs,hk,rfl⟩ := parameters n hz
    rw [shell_at s k hs hk]
    have eq := (border_parameters (r := (s:ℤ)) (k := (k:ℤ)) (by omega) (by omega) (by omega)).1
    simp only [radius,abs_eq_max_neg] at eq ⊢
    constructor
    · intro hi
      have hs' : s ≤ r := by
        by_contra! h
        have := Nat.pow_le_pow_left (show 2*r+1 ≤ 2*s-1 by omega) 2
        omega
      omega
    · intro hh
      have sr : s ≤ r := by omega
      have := Nat.pow_le_pow_left (show 2*s+1 ≤ 2*r+1 by omega) 2
      rw [shell_size s hs] at this
      omega
  refine ⟨spiral_bijective,sq,?_⟩
  intro r hr
  constructor
  · rw [shell_at r (4*r-1) hr (by omega)]
    simp only [border]
    split_ifs <;> ext <;> omega
  intro i hi
  by_cases h : i < (2*r-1)^2
  · have q := (sq i (r-1)).mp (by rwa [show 2*(r-1)+1=2*r-1 by omega])
    simp only [abs_eq_max_neg] at q
    omega
  let k := i-(2*r-1)^2
  have ek : i = (2*r-1)^2+k := by dsimp [k]; omega
  have ek' : k < 4*r-1 := by omega
  rw [ek,shell_at r k hr (by omega)]
  simp only [border]
  split_ifs <;> omega

private theorem sum_neighbors (g : ℤ × ℤ → ℤ) (i : ℕ) (S : Finset ℕ)
    (hs : ∀ j, j ∈ S ↔ Adjacent (spiralCell j) (spiralCell i)) :
    let x := (spiralCell i).1
    let y := (spiralCell i).2
    (∑ j ∈ S, g (spiralCell j)) = g (x-1,y)+g (x+1,y)+g (x,y-1)+g (x,y+1) := by
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L135-L135 (via LTS Wiki)
  let neigh (x y : ℤ) : Finset (ℤ × ℤ) := {(x-1,y),(x+1,y),(x,y-1),(x,y+1)}

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L137-L140 (via LTS Wiki)
  have neigh_mem (x y : ℤ) (v : ℤ × ℤ) : v∈neigh x y ↔ Adjacent v (x,y) := by
    obtain ⟨a,b⟩ := v
    simp only [neigh,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,Adjacent,abs_eq_max_neg]
    omega

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/17223c22df21a74cb97e7c85c5bb79c281c38975/proofs/oeis-a358337.R1.H1.lean#L142-L151 (via LTS Wiki)
  have neigh_sum (g : ℤ × ℤ → ℤ) (x y : ℤ) :
      (neigh x y).sum g = g (x-1,y)+g (x+1,y)+g (x,y-1)+g (x,y+1) := by
    have edge1 : (x-1,y)∉({(x+1,y),(x,y-1),(x,y+1)} : Finset (ℤ×ℤ)) := by
      simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq];omega
    have edge2 : (x+1,y)∉({(x,y-1),(x,y+1)} : Finset (ℤ×ℤ)) := by
      simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq];omega
    have edge3 : (x,y-1)∉({(x,y+1)} : Finset (ℤ×ℤ)) := by
      simp only [Finset.mem_singleton,Prod.mk.injEq];omega
    dsimp only [neigh]
    rw [Finset.sum_insert edge1,Finset.sum_insert edge2,Finset.sum_insert edge3,Finset.sum_singleton]
    ring
  dsimp only
  rw [← neigh_sum]
  apply Finset.sum_bij (fun j _ => spiralCell j)
  · intro j hj
    rw [neigh_mem]
    exact (hs j).mp hj
  · intro j _ k _ he
    exact grid_facts.1.1 he
  · intro u hu
    obtain ⟨j,rfl⟩ := grid_facts.1.2 u
    exact ⟨j,(hs j).mpr ((neigh_mem ..).mp hu), rfl⟩
  · intros; rfl

private theorem integrate_pair (g : ℤ → ℤ) :
    ∃ f : ℤ → ℤ, ∀ x, f x + f (x+1) = g x := by
  let p : ℕ → ℤ := Nat.rec 0 (fun n a => g n - a)
  let q : ℕ → ℤ := Nat.rec 0 (fun n a => g (-((n:ℤ)+1)) - a)
  let f : ℤ → ℤ := fun z => if 0 ≤ z then p z.toNat else q (-z).toNat
  refine ⟨f, ?_⟩
  intro x
  by_cases hx : 0 ≤ x
  · have h : p (x.toNat+1) = g x.toNat - p x.toNat := rfl
    simp only [f, if_pos hx, if_pos (show 0 ≤ x+1 by omega),
      show (x+1).toNat = x.toNat+1 by omega, h, Int.toNat_of_nonneg hx]
    ring
  · have eq (z : ℤ) (hz : z ≤ 0) : f z = q (-z).toNat := by
      rcases hz.eq_or_lt with rfl | hlt
      · rfl
      exact if_neg (by omega)
    rw [eq x (by omega), eq (x+1) (by omega)]
    let i := (-(x+1)).toNat
    rw [show (-x).toNat = i + 1 by dsimp [i]; omega]
    change (g (-((i:ℤ)+1)) - q i) + q i = _
    rw [sub_add_cancel, show -((i:ℤ)+1) = x by dsimp [i]; omega]

private theorem plane_wave (d : ℤ) :
    ∃ f : ℤ × ℤ → ℤ,
    (∀ x y, f (x,y) = f (x-1,y)+f (x+1,y)+f (x,y-1)+f (x,y+1)) ∧
    (∀ x y, x+y < d → f (x,y) = 0) ∧
    (∀ x y, x+y = d → f (x,y) = if x%2 = 0 then 1 else -1) ∧
    (∀ x y, x+y = d+1 → f (x,y) = if x%2 = 0 then -x else x) := by
  choose I hI using integrate_pair
  let e : ℤ → ℤ := fun x => if x%2 = 0 then 1 else -1
  let v : ℤ → ℤ := fun x => if x%2 = 0 then -x else x
  let rows : ℕ → (ℤ → ℤ) × (ℤ → ℤ) :=
    Nat.rec (e,v) (fun _ a => (a.2, I (fun x => a.2 x - a.1 (x-1) - a.1 x)))
  let a (n : ℕ) := (rows n).1
  let F : ℤ → ℤ → ℤ := fun k x => if k < d then 0 else a (k-d).toNat x
  have lo {k : ℤ} (hk : k < d) (x : ℤ) : F k x = 0 := if_pos hk
  have first (x : ℤ) : F d x = e x := by simp [F]; rfl
  have next (x : ℤ) : F (d+1) x = v x := by simp [F]; rfl
  refine ⟨fun u => F (u.1+u.2) u.1, ?_, fun x y h => lo h x,
    fun x y h => by simpa only [h] using first x,
    fun x y h => by simpa only [h] using next x⟩
  intro x y
  simp only [show x-1+y=x+y-1 by ring, show x+1+y=x+y+1 by ring,
    show x+(y-1)=x+y-1 by ring, show x+(y+1)=x+y+1 by ring]
  generalize x+y=k
  by_cases h : k+1 < d
  · rw [lo (by omega), lo (by omega), lo h, lo (by omega), lo h]
    simp
  by_cases h₁ : k+1 = d
  · rw [lo (by omega), lo (by omega), lo (k := k-1) (by omega), h₁, first, first]
    unfold e
    split_ifs <;> omega
  by_cases h₂ : k = d
  · subst k
    rw [first, lo (by omega), next, lo (by omega), next]
    unfold e v
    split_ifs <;> omega
  let i := (k-d-1).toNat
  have hr : d < k := by omega
  have hh := hI (fun x => a (i+1) x - a i (x-1) - a i x) x
  have H (z : ℤ) : F (k+1) z =
      I (fun x => a (i+1) x - a i (x-1) - a i x) z := by
    simp only [F, if_neg (not_lt.mpr (by omega : d ≤ k+1)),
      show (k+1-d).toNat = i+2 by dsimp [i]; omega]
    rfl
  rw [H,H]
  simp only [F, if_neg (not_lt.mpr hr.le), if_neg (not_lt.mpr (by omega : d ≤ k-1)),
    show (k-d).toNat=i+1 by dsimp [i]; omega, show (k-1-d).toNat=i by dsimp [i]; omega]
  linarith

private theorem face_limit (d : ℤ) (a b : ℤ × ℤ) (hne : a ≠ b)
    (ht : (∀ f : ℤ × ℤ → ℤ, (∀ x y : ℤ, f (x,y) = f (x-1,y)+f (x+1,y)+f (x,y-1)+f (x,y+1)) →
      (∀ u : ℤ × ℤ, |u.1|+|u.2| ≤ d → f u = 0) → f a = f b)) :
    (a.1+a.2 ≤ d ∧ b.1+b.2 ≤ d) ∨
      (a.1+a.2 = d+1 ∧ b.1+b.2 = d+1 ∧ a.1%2 = b.1%2) := by
  have pin (l : ℤ) (hl : d < l) :
      ∃ f : ℤ × ℤ → ℤ, f a = f b ∧
      (∀ x y, x+y < l → f (x,y) = 0) ∧
      (∀ x y, x+y = l → f (x,y) = if x%2 = 0 then 1 else -1) ∧
      (∀ x y, x+y = l+1 → f (x,y) = if x%2 = 0 then -x else x) := by
    obtain ⟨f,hf,hz,he⟩ := plane_wave l
    exact ⟨f, ht f hf (fun u hu => hz u.1 u.2 (by simp only [abs_eq_max_neg] at hu; omega)), hz, he⟩
  rcases le_or_gt (max (a.1+a.2) (b.1+b.2)) d with h | h
  · left; omega
  right
  obtain ⟨f,hf,hz,he,-⟩ := pin _ h
  have ha : a.1+a.2 = b.1+b.2 := by
    by_contra hh
    rcases lt_or_gt_of_ne hh with l | l
    · rw [hz a.1 a.2 (by omega), he b.1 b.2 (by omega)] at hf
      split at hf <;> omega
    rw [he a.1 a.2 (by omega), hz b.1 b.2 (by omega)] at hf
    split at hf <;> omega
  rw [he a.1 a.2 (by omega), he b.1 b.2 (by omega)] at hf
  have par : a.1%2 = b.1%2 := by split_ifs at hf <;> omega
  have lt : a.1+a.2 ≤ d+1 := by
    by_contra! bad
    obtain ⟨g,hg,-,-,hv⟩ := pin (a.1+a.2-1) (by omega)
    rw [hv a.1 a.2 (by omega), hv b.1 b.2 (by omega)] at hg
    apply hne
    split_ifs at hg <;> ext <;> omega
  omega

private theorem edge_limits_aux (d : ℤ) (a b : ℤ × ℤ) (hne : a ≠ b)
    (ht : (∀ f : ℤ × ℤ → ℤ, (∀ x y : ℤ, f (x,y) = f (x-1,y)+f (x+1,y)+f (x,y-1)+f (x,y+1)) →
      (∀ u : ℤ × ℤ, |u.1|+|u.2| ≤ d → f u = 0) → f a = f b)) :
    (|a.1|+|a.2| ≤ d ∧ |b.1|+|b.2| ≤ d) ∨
      (|a.1|+|a.2| = d+1 ∧ |b.1|+|b.2| = d+1) := by
  have go (s t : Bool) :
      ((if s then -a.1 else a.1) + (if t then -a.2 else a.2) ≤ d ∧
       (if s then -b.1 else b.1) + (if t then -b.2 else b.2) ≤ d) ∨
      ((if s then -a.1 else a.1) + (if t then -a.2 else a.2) = d+1 ∧
       (if s then -b.1 else b.1) + (if t then -b.2 else b.2) = d+1) := by
    let ρ : ℤ × ℤ → ℤ × ℤ := fun u =>
      (if s then -u.1 else u.1, if t then -u.2 else u.2)
    have inj : Function.Injective ρ := by
      apply Function.LeftInverse.injective (g := ρ)
      intro u
      cases s <;> cases t <;> simp [ρ]
    have k : ((ρ a).1+(ρ a).2 ≤ d ∧ (ρ b).1+(ρ b).2 ≤ d) ∨
        ((ρ a).1+(ρ a).2 = d+1 ∧ (ρ b).1+(ρ b).2 = d+1) := by
      suffices (∀ f : ℤ × ℤ → ℤ, (∀ x y : ℤ, f (x,y) = f (x-1,y)+f (x+1,y)+f (x,y-1)+f (x,y+1)) →
          (∀ u : ℤ × ℤ, |u.1|+|u.2| ≤ d → f u = 0) → f (ρ a) = f (ρ b)) from
        by have := face_limit d (ρ a) (ρ b) (inj.ne hne) this; omega
      intro f hf hz
      apply ht (f ∘ ρ)
      · intro x y
        have he := hf (ρ (x,y)).1 (ρ (x,y)).2
        cases s <;> cases t <;>
          simp [ρ, sub_eq_add_neg, add_comm, add_left_comm] at he ⊢ <;> exact he
      · intro u hu
        apply hz
        cases s <;> cases t <;> simpa [ρ]
    exact k
  have r := go false false
  have s := go true false
  have t := go false true
  have u := go true true
  simp only [Bool.false_eq_true, if_false, if_true] at r s t u
  simp only [abs_eq_max_neg]
  omega

private theorem edge_limits (d : ℤ) (a b : ℤ × ℤ) (hne : a ≠ b)
    (ht : (∀ f : ℤ × ℤ → ℤ, (∀ x y : ℤ, f (x,y) = f (x-1,y)+f (x+1,y)+f (x,y-1)+f (x,y+1)) →
      (∀ u : ℤ × ℤ, |u.1|+|u.2| ≤ d → f u = 0) → f a = f b)) :
    |a.1|+|a.2| ≤ d+1 ∧ |b.1|+|b.2| ≤ d+1 := by
  have := edge_limits_aux d a b hne ht
  omega

private theorem separate_window (A : ℤ × ℤ → ℤ) (d : ℤ) (S : Finset ((ℤ × ℤ) × (ℤ × ℤ)))
    (hs : ∀ p ∈ S, (∀ f : ℤ × ℤ → ℤ, (∀ x y : ℤ, f (x,y) = f (x-1,y)+f (x+1,y)+f (x,y-1)+f (x,y+1)) →
      (∀ u : ℤ × ℤ, |u.1|+|u.2| ≤ d → f u = 0) → f (p.1) = f (p.2)) → A p.1 ≠ A p.2) :
    ∃ g : ℤ × ℤ → ℤ, (∀ x y : ℤ, g (x,y) = g (x-1,y)+g (x+1,y)+g (x,y-1)+g (x,y+1)) ∧
      (∀ u : ℤ × ℤ, |u.1|+|u.2| ≤ d → g u = 0) ∧
      ∀ p ∈ S, A p.1 + g (p.1) ≠ A p.2 + g (p.2) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp, by simp, by simp⟩
  | @insert p T _ ih =>
    obtain ⟨g,hg,hg0,hsep⟩ := ih (fun u hu => hs u (mem_insert_of_mem hu))
    by_cases e : A p.1 + g (p.1) = A p.2 + g (p.2)
    · have hn : ¬ (∀ f : ℤ × ℤ → ℤ, (∀ x y : ℤ, f (x,y) = f (x-1,y)+f (x+1,y)+f (x,y-1)+f (x,y+1)) →
      (∀ u : ℤ × ℤ, |u.1|+|u.2| ≤ d → f u = 0) → f (p.1) = f (p.2)) := by
        intro h
        exact hs p (mem_insert_self ..) h (by have := h g hg hg0; omega)
      push Not at hn
      obtain ⟨f,hf,hf0,hp⟩ := hn
      let B (i : ℤ × ℤ) := A i + g (i)
      let C (i : ℤ × ℤ) := f (i)
      let M : ℤ := 1 + ∑ u ∈ insert p T, |B u.1 - B u.2|
      refine ⟨fun z => g z + M * f z, ?_, ?_, ?_⟩
      · intro x y
        dsimp only
        rw [hg x y, hf x y]
        ring
      · intro u hu
        dsimp only
        rw [hg0 _ hu, hf0 _ hu]
        ring
      intro u hu he
      have hz : B u.1 - B u.2 = M * (C u.2 - C u.1) := by
        dsimp only [B,C]
        linear_combination he
      have hlt : |B u.1-B u.2| < M := by
        have h := single_le_sum (f := fun i : (ℤ × ℤ) × (ℤ × ℤ) => |B i.1 - B i.2|)
          (fun i _ => abs_nonneg _) hu
        dsimp only [M]
        omega
      have ht : C u.1 = C u.2 := by
        by_contra hn
        have h1 : 1 ≤ |C u.2-C u.1| := by
          have := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hn))
          omega
        have h0 : 0 ≤ M := (abs_nonneg _).trans hlt.le
        have h2 := mul_le_mul_of_nonneg_left h1 h0
        rw [hz,abs_mul,abs_of_nonneg h0] at hlt
        rw [mul_one] at h2
        omega
      rcases mem_insert.mp hu with rfl | hu
      · exact hp ht
      rw [ht, sub_self, mul_zero] at hz
      exact hsep u hu (sub_eq_zero.mp hz)
    refine ⟨g,hg,hg0,?_⟩
    intro u hu
    rcases mem_insert.mp hu with rfl | hu
    · exact e
    exact hsep u hu


-- Earliest spiral construction adapted from @perturbedmuffin.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/009e047ce169759d48afe90db47e73e2d51f3fdf/reductions/oeis-a358337.R1.lean#L39-L139 (via LTS Wiki)
theorem step (q : ℕ → ℤ) (n : ℕ) :
    ∃ v : ℤ, (∃ b, IsSumSpiral b ∧ ∀ i < n, b i = q i) →
      (∃ b, IsSumSpiral b ∧ (∀ i < n, b i = q i) ∧ b n = v) ∧
      ∀ b, IsSumSpiral b → (∀ i < n, b i = q i) → priority v ≤ priority (b n) := by
  classical
  by_cases h : ∃ b, IsSumSpiral b ∧ ∀ i < n, b i = q i
  · have hne : ∃ k : ℕ, ∃ b, IsSumSpiral b ∧ (∀ i < n, b i = q i) ∧ priority (b n) = k := by
      obtain ⟨b, hb, hbq⟩ := h
      exact ⟨_, b, hb, hbq, rfl⟩
    obtain ⟨b, hb, hbq, hbk⟩ := Nat.find_spec hne
    refine ⟨b n, fun _ => ⟨⟨b, hb, hbq, rfl⟩, ?_⟩⟩
    intro b' hb' hb'q
    rw [hbk]
    exact Nat.find_min' hne ⟨b', hb', hb'q, rfl⟩
  · exact ⟨0, fun h' => absurd h' h⟩

private theorem earliest (h1 : ∃ a : ℕ → ℤ, IsSumSpiral a) :
    ∃ a : ℕ → ℤ, IsSumSpiral a ∧
      (∀ b : ℕ → ℤ, IsSumSpiral b → ∀ n : ℕ,
        (∀ i < n, a i = b i) → priority (a n) ≤ priority (b n)) := by
  choose f hf using step
  let P : ℕ → ℕ → ℤ := fun n =>
    Nat.rec (motive := fun _ => ℕ → ℤ) (fun _ => (0 : ℤ))
      (fun k qk => Function.update qk k (f qk k)) n
  have hP : ∀ k, P (k + 1) = Function.update (P k) k (f (P k) k) := fun k => rfl
  -- the prefixes are consistent
  have hstab : ∀ k i, i < k → P k i = P (i + 1) i := by
    intro k
    induction k with
    | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
    | succ k ih =>
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · rw [hP k, Function.update_apply, if_neg (by omega)]
        exact ih i hlt
      · subst heq
        rfl
  -- every prefix extends to a sum spiral
  have hgood : ∀ k, ∃ b, IsSumSpiral b ∧ ∀ i < k, b i = P k i := by
    intro k
    induction k with
    | zero =>
      obtain ⟨b, hb⟩ := h1
      exact ⟨b, hb, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ k ih =>
      obtain ⟨⟨b, hb, hbq, hbk⟩, _⟩ := hf (P k) k ih
      refine ⟨b, hb, fun i hi => ?_⟩
      rw [hP k, Function.update_apply]
      split_ifs with hik
      · subst hik
        exact hbk
      · exact hbq i (by omega)
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℤ, ∀ n, a n = P (n + 1) n := ⟨_, fun n => rfl⟩
  -- `a` agrees with the extension of the prefix of length `k` below `k`
  have hagree : ∀ k, ∃ b, IsSumSpiral b ∧ ∀ i < k, b i = a i := by
    intro k
    obtain ⟨b, hb, hbq⟩ := hgood k
    exact ⟨b, hb, fun i hi => by rw [hbq i hi, hstab k i hi, ha i]⟩
  have hspiral : IsSumSpiral a := by
    constructor
    · have key : ∀ i j, i < j → a i = a j → False := by
        intro i j hlt he
        obtain ⟨b, hb, hbq⟩ := hagree (j + 1)
        have := hb.1 ((hbq i (by omega)).trans (he.trans (hbq j (by omega)).symm))
        omega
      intro i j hij
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · exact key i j hlt hij
      · exact key j i hlt hij.symm
    · intro n
      obtain ⟨b0, hb0⟩ := h1
      obtain ⟨N, hN, -⟩ := hb0.2 n
      obtain ⟨b, hb, hbq⟩ := hagree (N.sup id + n + 1)
      have hlt : ∀ i ∈ N, i < N.sup id + n + 1 := by
        intro i hi
        have := Finset.le_sup (f := id) hi
        simp only [id] at this
        omega
      obtain ⟨N', hN', hbn⟩ := hb.2 n
      have hNN : N' = N := by
        ext i
        rw [hN', hN]
      refine ⟨N, hN, ?_⟩
      rw [← hbq n (by omega), hbn, hNN]
      exact Finset.sum_congr rfl (fun i hi => hbq i (hlt i hi))
  have hmin : ∀ b : ℕ → ℤ, IsSumSpiral b → ∀ n : ℕ,
      (∀ i < n, a i = b i) → priority (a n) ≤ priority (b n) := by
    intro b hb n hbn
    have hv : a n = f (P n) n := by
      rw [ha n, hP n, Function.update_apply, if_pos rfl]
    rw [hv]
    exact (hf (P n) n (hgood n)).2 b hb (fun i hi => by rw [← hbn i hi, ha i, hstab n i hi])
  exact ⟨a, hspiral, hmin⟩


/- A harmonic field on a diamond has a globally injective extension iff it already
separates all pairs indistinguishable by perturbations zero there. These pairs lie
in the diamond enlarged by one layer, by edge_limits. -/
set_option maxHeartbeats 1500000 in
theorem complete_iff (d : ℤ) (F : ℤ × ℤ → ℤ)
    (hF : ∀ x y, F (x,y) = F (x-1,y)+F (x+1,y)+F (x,y-1)+F (x,y+1)) :
    (∃ G : ℤ × ℤ → ℤ, Function.Injective G ∧
      (∀ x y, G (x,y) = G (x-1,y)+G (x+1,y)+G (x,y-1)+G (x,y+1)) ∧
      (∀ u : ℤ × ℤ, |u.1|+|u.2| ≤ d → G u = F u)) ↔
    (∀ a b : ℤ × ℤ, a ≠ b →
      (∀ f : ℤ × ℤ → ℤ, (∀ x y, f (x,y) = f (x-1,y)+f (x+1,y)+f (x,y-1)+f (x,y+1)) →
        (∀ u : ℤ × ℤ, |u.1|+|u.2| ≤ d → f u = 0) → f a = f b) → F a ≠ F b) := by
  classical
  constructor
  · rintro ⟨G,hi,hG,hg⟩ a b hn ht he
    have hh := ht (fun u => G u - F u)
      (by intro x y; rw [hG x y,hF x y]; ring)
      (fun u hu => sub_eq_zero.mpr (hg u hu))
    exact hn (hi (by omega))
  intro hsep
  let Good (k : ℕ) (A : ℤ × ℤ → ℤ) :=
    (∀ x y, A (x,y) = A (x-1,y)+A (x+1,y)+A (x,y-1)+A (x,y+1)) ∧
    (∀ a b : ℤ × ℤ, a ≠ b →
      (∀ f : ℤ × ℤ → ℤ, (∀ x y, f (x,y) = f (x-1,y)+f (x+1,y)+f (x,y-1)+f (x,y+1)) →
        (∀ u : ℤ × ℤ, |u.1|+|u.2| ≤ d+k → f u = 0) → f a = f b) → A a ≠ A b)
  have extend (k : ℕ) (A : {A // Good k A}) :
      ∃ B : {B // Good (k+1) B}, ∀ u : ℤ × ℤ, |u.1|+|u.2| ≤ d+k → B.val u = A.val u := by
    let r : ℤ := d + k + 2
    let I := Icc (-r) r ×ˢ Icc (-r) r
    let S := (I ×ˢ I).filter fun p => p.1 ≠ p.2
    obtain ⟨g,hg,hz,hnew⟩ := separate_window A.val (d+k) S
      (fun p hp => A.property.2 p.1 p.2 (mem_filter.mp hp).2)
    refine ⟨⟨fun u => A.val u + g u, ?_, ?_⟩, ?_⟩
    · intro x y
      dsimp only
      rw [A.property.1 x y,hg x y]
      ring
    · intro a b hab ht
      have h := edge_limits _ a b hab ht
      apply hnew (a,b)
      apply mem_filter.mpr
      refine ⟨?_, hab⟩
      simp only [mem_product, mem_Icc, I, r]
      simp only [abs_eq_max_neg] at h
      omega
    · intro u hu
      exact add_eq_left.mpr (hz u hu)
  choose inc hinc using extend
  have h0 : Good 0 F := by simpa only [Good,Nat.cast_zero,add_zero] using And.intro hF hsep
  let A : ∀ k : ℕ, {A // Good k A} := Nat.rec (motive := fun k => {A // Good k A}) ⟨F,h0⟩ inc
  have agree (u : ℤ × ℤ) (i j : ℕ) (hij : i ≤ j) (hi : |u.1|+|u.2| ≤ d+i) :
      (A i).val u = (A j).val u := by
    induction j, hij using Nat.le_induction with
    | base => rfl
    | succ k hk ih => exact ih.trans (hinc k (A k) u (by omega)).symm
  let n (u : ℤ × ℤ) := (|u.1|+|u.2|-d).toNat
  let G (u : ℤ × ℤ) := (A (n u)).val u
  have stab (u : ℤ × ℤ) (k : ℕ) (hk : |u.1|+|u.2| ≤ d+k) :
      G u = (A k).val u := agree u (n u) k (by dsimp [n]; omega) (by dsimp [n]; omega)
  refine ⟨G, ?_, ?_, fun u hu => stab u 0 (by omega)⟩
  · intro a b he
    let k := n a + n b
    have ha : |a.1|+|a.2| ≤ d+k := by dsimp [k,n]; omega
    have hb : |b.1|+|b.2| ≤ d+k := by dsimp [k,n]; omega
    rw [stab a k ha, stab b k hb] at he
    by_contra hn
    exact (A k).property.2 a b hn (fun f _ hz => (hz a ha).trans (hz b hb).symm) he
  · intro x y
    let k := n (x,y) + 1
    have e (u : ℤ × ℤ) (hu : |u.1|+|u.2| ≤ |x|+|y|+1) :=
      stab u k (by dsimp [k,n]; omega)
    rw [e (x,y), e (x-1,y), e (x+1,y), e (x,y-1), e (x,y+1)]
    · exact (A k).property.1 x y
    all_goals simp only [abs_eq_max_neg]; omega

/-- Reflect the horizontal coordinate, so the active face has equation x+y=2r. -/
private theorem spiral_iff (F : ℤ × ℤ → ℤ) :
    IsSumSpiral (fun i => F (-(spiralCell i).1,(spiralCell i).2)) ↔
    Function.Injective F ∧ (∀ x y, F (x,y) = F (x-1,y)+F (x+1,y)+F (x,y-1)+F (x,y+1)) := by
  classical
  let G (u : ℤ × ℤ) := F (-u.1,u.2)
  have pick (i : ℕ) : ∃ S : Finset ℕ, ∀ j, j ∈ S ↔ Adjacent (spiralCell j) (spiralCell i) := by
    let x := (spiralCell i).1
    let y := (spiralCell i).2
    let I : Finset (ℤ × ℤ) := {(x-1,y),(x+1,y),(x,y-1),(x,y+1)}
    refine ⟨I.preimage spiralCell grid_facts.1.1.injOn, ?_⟩
    intro j
    rw [mem_preimage]
    simp only [I,x,y,mem_insert,mem_singleton,Prod.ext_iff,Adjacent,abs_eq_max_neg]
    omega
  constructor
  · intro hs
    constructor
    · rintro ⟨x,y⟩ ⟨a,b⟩ he
      obtain ⟨i,hi⟩ := grid_facts.1.2 (-x,y)
      obtain ⟨j,hj⟩ := grid_facts.1.2 (-a,b)
      have e : i = j := hs.1 (by simpa only [hi,hj,neg_neg] using he)
      rw [e,hj] at hi
      simpa using hi.symm
    · intro x y
      obtain ⟨i,hi⟩ := grid_facts.1.2 (-x,y)
      obtain ⟨S,hS,h⟩ := hs.2 i
      change G (spiralCell i) = ∑ j ∈ S, G (spiralCell j) at h
      rw [sum_neighbors G i S hS] at h
      simpa [hi,G,sub_eq_add_neg,add_comm,add_left_comm] using h
  · rintro ⟨hin,hF⟩
    constructor
    · intro i j he
      apply grid_facts.1.1
      have hh := hin he
      simp only [Prod.mk.injEq, neg_inj] at hh
      exact Prod.ext hh.1 hh.2
    intro i
    obtain ⟨S,hS⟩ := pick i
    refine ⟨S,hS,?_⟩
    change G (spiralCell i) = ∑ j ∈ S, G (spiralCell j)
    rw [sum_neighbors G i S hS]
    simpa [G,sub_eq_add_neg, add_comm,add_left_comm] using
      hF (-(spiralCell i).1) (spiralCell i).2

private theorem canonical :
    ∃ F : ℤ × ℤ → ℤ,
      IsSumSpiral (fun i => F (-(spiralCell i).1,(spiralCell i).2)) ∧
      (∀ b : ℕ → ℤ, IsSumSpiral b → ∀ n : ℕ,
        (∀ i < n, F (-(spiralCell i).1,(spiralCell i).2) = b i) →
          priority (F (-(spiralCell n).1,(spiralCell n).2)) ≤ priority (b n)) := by
  classical
  have he : ∃ a : ℕ → ℤ, IsSumSpiral a := by
    obtain ⟨G,hi,hG,-⟩ := (complete_iff (-2) (fun _ => 0) (by simp)).2 (by
      intro a b hab ht
      have h := edge_limits (-2) a b hab ht
      have := abs_nonneg a.1
      have := abs_nonneg a.2
      omega)
    exact ⟨_, (spiral_iff G).2 ⟨hi,hG⟩⟩
  obtain ⟨a,hs,hmin⟩ := earliest he
  let F (u : ℤ × ℤ) := a (Function.invFun spiralCell (-u.1,u.2))
  have eq : (fun i => F (-(spiralCell i).1,(spiralCell i).2)) = a := by
    funext i
    simp [F,Function.leftInverse_invFun grid_facts.1.1 i]
  refine ⟨F, eq.symm ▸ hs, ?_⟩
  intro b hb n hbn
  apply (congrArg priority (congrFun eq n)).le.trans
  apply hmin b hb
  intro i hi
  exact (congrFun eq i).symm.trans (hbn i hi)

/-- Zero in a diamond forces an alternating string on the next open edge. -/
private theorem string (d : ℤ) (f : ℤ × ℤ → ℤ)
    (hf : ∀ x y, f (x,y) = f (x-1,y)+f (x+1,y)+f (x,y-1)+f (x,y+1))
    (hz : ∀ u : ℤ × ℤ, |u.1|+|u.2| ≤ d → f u = 0)
    (x y : ℤ) (hx : 0 < x) (hy : 0 < y) (he : x+y = d+1) :
    f (x,y) = if x%2 = 0 then -f (1,d) else f (1,d) := by
  have aux (i : ℕ) (hi : (i:ℤ)<d) :
      f (i+1,d-i) = if ((i:ℤ)+1)%2=0 then -f (1,d) else f (1,d) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h := hf (i+1) (d-(i+1))
      rw [hz (i+1,d-(i+1)) (by simp only [abs_eq_max_neg]; omega),
          hz (i+1-1,d-(i+1)) (by simp only [abs_eq_max_neg]; omega),
          hz (i+1,d-(i+1)-1) (by simp only [abs_eq_max_neg]; omega),
          show d-((i:ℤ)+1)+1=d-i by omega, ih (by omega)] at h
      rw [Nat.cast_succ]
      split_ifs at h ⊢ <;> omega
  have h := aux (x-1).toNat (by omega)
  rwa [show (((x-1).toNat:ℤ)+1)=x by omega,
       show d-((x-1).toNat:ℤ)=y by omega] at h

private theorem active_limit (d : ℤ) (a b : ℤ × ℤ) (hne : a ≠ b)
    (ht : ∀ f : ℤ × ℤ → ℤ, (∀ x y, f (x,y) = f (x-1,y)+f (x+1,y)+f (x,y-1)+f (x,y+1)) →
      (∀ u : ℤ × ℤ, |u.1|+|u.2| ≤ d → f u = 0) → f a = f b) :
    (|a.1|+|a.2| ≤ d ∧ |b.1|+|b.2| ≤ d) ∨
    (a.1+a.2 < d ∧ b.1+b.2 < d) ∨
    (a.1+a.2 = d+1 ∧ b.1+b.2 = d+1 ∧ a.1%2 = b.1%2 ∧
     0 < a.1 ∧ 0 < a.2 ∧ 0 < b.1 ∧ 0 < b.2) := by
  rcases edge_limits_aux d a b hne ht with h | h
  · exact Or.inl h
  right
  rcases face_limit d a b hne ht with h' | h'
  · left
    simp only [abs_eq_max_neg] at h
    omega
  right
  have hx := face_limit d (-a.1,a.2) (-b.1,b.2)
    (by simpa [Prod.ext_iff] using hne) (by
      intro f hf hz
      apply ht (fun u => f (-u.1,u.2))
      · intro x y
        simpa [sub_eq_add_neg,add_comm,add_left_comm] using hf (-x) y
      · intro u hu
        apply hz
        simpa)
  have hy := face_limit d (a.1,-a.2) (b.1,-b.2)
    (by simpa [Prod.ext_iff] using hne) (by
      intro f hf hz
      apply ht (fun u => f (u.1,-u.2))
      · intro x y
        simpa [sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using hf x (-y)
      · intro u hu
        apply hz
        simpa)
  simp only [abs_eq_max_neg] at h hx hy
  simp only [Ne,Prod.ext_iff] at hne
  omega

/- The exact two-line criterion. The left side quantifies only over the prescribed
diamond values, with the point (r,r) assigned z. The right side needs no
infinite extension or arbitrary continuation on the neighboring edge. -/
set_option maxHeartbeats 1500000 in
theorem edit_iff (r : ℤ) (F : ℤ × ℤ → ℤ) (z : ℤ)
    (hi : Function.Injective F)
    (hf : ∀ x y, F (x,y) = F (x-1,y)+F (x+1,y)+F (x,y-1)+F (x,y+1)) :
    let d := 2*r
    let s (u : ℤ × ℤ) : ℤ :=
      (if u.1%2 = r%2 then 1 else -1) *
        (if u.1+u.2 = d then 1 else if u.1+u.2 = d+1 then -u.1 else 0)
    let B (u : ℤ × ℤ) := F u + (z-F (r,r))*s u
    (∃ G : ℤ × ℤ → ℤ, Function.Injective G ∧
      (∀ x y, G (x,y) = G (x-1,y)+G (x+1,y)+G (x,y-1)+G (x,y+1)) ∧
      (∀ u : ℤ × ℤ, |u.1|+|u.2| ≤ d → G u = B u)) ↔
    (∀ a b : ℤ × ℤ, a ≠ b →
      ((|a.1|+|a.2| ≤ d ∧ |b.1|+|b.2| ≤ d) ∨
      (a.1+a.2 = d+1 ∧ b.1+b.2 = d+1 ∧ a.1%2 = b.1%2 ∧
       0 < a.1 ∧ 0 < a.2 ∧ 0 < b.1 ∧ 0 < b.2)) → B a ≠ B b) := by
  intro d s B
  obtain ⟨f,hf',hz,he,hn⟩ := plane_wave d
  let c : ℤ := if r%2 = 0 then 1 else -1
  let A (u : ℤ × ℤ) := F u + (z-F (r,r))*(c*f u)
  have hA (x y : ℤ) : A (x,y) = A (x-1,y)+A (x+1,y)+A (x,y-1)+A (x,y+1) := by
    dsimp only [A]
    have h := hf x y
    have h' := hf' x y
    linear_combination h + (z - F (r,r)) * c * h'
  have agree (u : ℤ × ℤ) (hu : u.1+u.2 ≤ d+1) : A u = B u := by
    suffices c*f u = s u by simp only [A, B, this]
    by_cases h : u.1+u.2 = d
    · rw [he _ _ h]
      simp only [s,c,if_pos h]
      split_ifs <;> omega
    by_cases h' : u.1+u.2 = d+1
    · rw [hn _ _ h']
      simp only [s,c,if_neg h,if_pos h']
      split_ifs <;> simp only [one_mul,neg_mul] <;> omega
    simp [s,h,h',hz _ _ (by omega : u.1+u.2 < d)]
  have inner (u : ℤ × ℤ) (hu : |u.1|+|u.2| ≤ d) := agree u (by
    simp only [abs_eq_max_neg] at hu; omega)
  constructor
  · rintro ⟨G,hG,eG,vG⟩ a b hab hc
    have sep := (complete_iff d A hA).1
      ⟨G,hG,eG,fun u hu => (vG u hu).trans (inner u hu).symm⟩ a b hab
    rcases hc with ⟨ha,hb⟩ | ⟨ha,hb,hp,hx,hy,hx',hy'⟩
    · rw [← inner a ha, ← inner b hb]
      exact sep (fun g _ h => (h _ ha).trans (h _ hb).symm)
    rw [← agree a ha.le, ← agree b hb.le]
    apply sep
    intro g hg hg0
    rw [string d g hg hg0 _ _ hx hy ha, string d g hg hg0 _ _ hx' hy' hb, hp]
  · intro h
    have hh : ∃ G : ℤ × ℤ → ℤ, Function.Injective G ∧
        (∀ x y, G (x,y) = G (x-1,y)+G (x+1,y)+G (x,y-1)+G (x,y+1)) ∧
        (∀ u : ℤ × ℤ, |u.1|+|u.2| ≤ d → G u = A u) := by
      apply (complete_iff d A hA).2
      intro a b hab ht
      rcases active_limit d a b hab ht with h₁ | ⟨ha,hb⟩ | h₂
      · rw [inner a h₁.1,inner b h₁.2]
        exact h a b hab (Or.inl h₁)
      · simpa only [A,hz _ _ ha,hz _ _ hb,mul_zero,add_zero] using hi.ne hab
      rw [agree a h₂.1.le,agree b h₂.2.1.le]
      exact h a b hab (Or.inr h₂)
    obtain ⟨G,hiG,hG,eG⟩ := hh
    exact ⟨G,hiG,hG,fun u hu => (eG u hu).trans (inner u hu)⟩

/-- The gap center is determined by the alternating sums of odd-level records. -/
theorem alternating (F : ℤ × ℤ → ℤ)
    (hf : ∀ x y, F (x,y) = F (x-1,y)+F (x+1,y)+F (x,y-1)+F (x,y+1)) (r : ℕ) :
    Nat.rec (motive := fun _ => ℤ) (F (0,0)+F (-1,1))
      (fun j t => F (j,(j:ℤ)+1)-t) r = F (r,r) + F ((r:ℤ)-1,(r:ℤ)+1) := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    change F (r,(r:ℤ)+1) - Nat.rec (motive := fun _ => ℤ) (F (0,0)+F (-1,1)) (fun j t => F (j,(j:ℤ)+1)-t) r = _
    rw [ih, Nat.cast_succ, add_sub_cancel_right]
    have h := hf r (r+1)
    rw [add_sub_cancel_right] at h
    omega

/-- It suffices to inspect consecutive entries of the list sorted by intercept.
The conclusion works simultaneously for the whole interval of slopes. -/
theorem adjacent_gaps (P : ℤ × ℤ → Prop) (Y s : ℤ × ℤ → ℤ) (m : ℕ)
    (h : ∀ a b, P a → P b → a ≠ b → Y a ≤ Y b →
      (∀ w, P w → Y a < Y w → Y w < Y b → False) →
      (m:ℤ)*|s a - s b| < Y b - Y a) :
    ∀ a b, P a → P b → a ≠ b → (m:ℤ)*|s a - s b| < |Y a - Y b| := by
  have aux (n : ℕ) (a b) (ha : P a) (hb : P b) (hne : a ≠ b)
      (hle : Y a ≤ Y b) (hn : Y b - Y a ≤ n) :
      (m:ℤ)*|s a - s b| < Y b - Y a := by
    induction n generalizing a b with
    | zero =>
      apply h a b ha hb hne hle
      intros
      omega
    | succ n ih =>
      by_cases hw : ∃ w, P w ∧ Y a < Y w ∧ Y w < Y b
      · obtain ⟨w,hw,hl,hr⟩ := hw
        have h1 := ih a w ha hw (fun e => hl.ne (congrArg Y e)) hl.le (by omega)
        have h2 := ih w b hw hb (fun e => hr.ne (congrArg Y e)) hr.le (by omega)
        have h3 := mul_le_mul_of_nonneg_left (abs_sub_le (s a) (s w) (s b))
          (Int.natCast_nonneg m)
        rw [mul_add] at h3
        omega
      exact h a b ha hb hne hle (fun w h₁ h₂ h₃ => hw ⟨w,h₁,h₂,h₃⟩)
  intro a b ha hb hn
  rcases le_total (Y a) (Y b) with hle | hle
  · have := aux (Y b - Y a).toNat a b ha hb hn hle (by omega)
    simp only [abs_eq_max_neg] at this ⊢
    omega
  · have := aux (Y a - Y b).toNat b a hb ha hn.symm hle (by omega)
    rw [abs_sub_comm (s b) (s a)] at this
    simp only [abs_eq_max_neg] at this ⊢
    omega

/- Simultaneous finite conclusion at one radius. -/
set_option maxHeartbeats 2400000 in
theorem cover_at (F : ℤ × ℤ → ℤ)
    (hs : IsSumSpiral (fun i => F (-(spiralCell i).1,(spiralCell i).2)))
    (hmin : ∀ b : ℕ → ℤ, IsSumSpiral b → ∀ n : ℕ,
      (∀ i < n, F (-(spiralCell i).1,(spiralCell i).2) = b i) →
        priority (F (-(spiralCell n).1,(spiralCell n).2)) ≤ priority (b n))
    (m n : ℕ) (hn : 0 < n) :
    let r : ℤ := n
    let d := 2*r
    let s (u : ℤ × ℤ) : ℤ :=
      (if u.1%2 = r%2 then 1 else -1) *
        (if u.1+u.2 = d then 1 else if u.1+u.2 = d+1 then -u.1 else 0)
    let Y (u : ℤ × ℤ) := F u - F (r,r)*s u
    let P (j : ℤ) (u : ℤ × ℤ) :=
      if j = 0 then |u.1|+|u.2| ≤ d ∧ u.1+u.2 = d
      else if j = 1 then |u.1|+|u.2| ≤ d ∧ u ≠ (r,r) ∧ u ≠ (r-1,r+1)
      else 0 < u.1 ∧ 0 < u.2 ∧ u.1+u.2 = d+1 ∧ u.1%2 = j%2
    (m:ℤ) < |F (r,r)| →
    (∀ u : ℤ × ℤ, |u.1|+|u.2| ≤ d → u.1+u.2 < d →
      (m:ℤ) < |F (r,r) + F (r-1,r+1) - F u|) →
    (∀ j : ℤ, 0 ≤ j → j ≤ 3 →
      ∀ a b, P j a → P j b → a ≠ b → Y a ≤ Y b →
        (∀ w, P j w → Y a < Y w → Y w < Y b → False) →
        (m:ℤ)*|s a - s b| < Y b - Y a) →
    ∀ z : ℤ, |z| ≤ m → ∃ u : ℤ × ℤ, |u.1|+|u.2| ≤ d ∧ u.1+u.2 < d ∧ F u = z := by
  intro r d s Y P hv hgap hsep z hz
  obtain ⟨hi,hf⟩ := (spiral_iff F).1 hs
  by_contra miss
  let B (u : ℤ × ℤ) := F u + (z-F (r,r))*s u
  have center : B (r,r) = z := by
    simp [B,s,show r+r=d by dsimp [d]; omega]
  have old (u : ℤ × ℤ) (hu : u.1+u.2 < d) : B u = F u := by
    simp [B,s,show u.1+u.2 ≠ d by omega,show u.1+u.2 ≠ d+1 by omega]
  have first : B (r-1,r+1) = F (r,r) + F (r-1,r+1) - z := by
    simp only [B,s,if_neg (show (r-1)%2 ≠ r%2 by omega),
      if_pos (show r-1+(r+1)=d by dsimp [d]; omega)]
    ring
  have apart (j : ℤ) (h0 : 0 ≤ j) (h3 : j ≤ 3) (a b)
      (ha : P j a) (hb : P j b) (hab : a ≠ b) : B a ≠ B b := by
    intro he
    have H := adjacent_gaps (P j) Y s m (hsep j h0 h3) a b ha hb hab
    have eq : Y a - Y b = z*(s b - s a) := by
      dsimp only [B] at he
      dsimp only [Y]
      linear_combination he
    rw [eq,abs_mul,abs_sub_comm (s b) (s a)] at H
    exact (not_le_of_gt H) (mul_le_mul_of_nonneg_right hz (abs_nonneg _))
  have special (a b : ℤ × ℤ) (ha : |a.1|+|a.2| ≤ d) (hb : |b.1|+|b.2| ≤ d)
      (hab : a ≠ b) (h : a = (r,r) ∨ a = (r-1,r+1)) : B a ≠ B b := by
    by_cases h' : b.1+b.2 = d
    · apply apart 0 (by omega) (by omega) a b _ _ hab
      · simp only [P,if_true]
        refine ⟨ha,?_⟩
        rcases h with rfl | rfl <;> dsimp only [d] <;> omega
      · exact ⟨hb,h'⟩
    have lt : b.1+b.2 < d := by simp only [abs_eq_max_neg] at hb; omega
    rw [old b lt]
    rcases h with rfl | rfl
    · rw [center]
      exact fun he => miss ⟨b,hb,lt,he.symm⟩
    rw [first]
    intro he
    have h := hgap b hb lt
    rw [show F (r,r)+F (r-1,r+1)-F b=z by omega] at h
    omega
  have ok : ∃ G : ℤ × ℤ → ℤ, Function.Injective G ∧
      (∀ x y, G (x,y) = G (x-1,y)+G (x+1,y)+G (x,y-1)+G (x,y+1)) ∧
      (∀ u : ℤ × ℤ, |u.1|+|u.2| ≤ d → G u = B u) := by
    apply (edit_iff r F z hi hf).2
    intro a b hab hc
    change B a ≠ B b
    rcases hc with ⟨ha,hb⟩ | ⟨ha,hb,hp,hx,hy,hx',hy'⟩
    · by_cases h : a = (r,r) ∨ a = (r-1,r+1)
      · exact special a b ha hb hab h
      by_cases h' : b = (r,r) ∨ b = (r-1,r+1)
      · exact (special b a hb ha hab.symm h').symm
      exact apart 1 (by omega) (by omega) a b ⟨ha,not_or.mp h⟩ ⟨hb,not_or.mp h'⟩ hab
    apply apart (a.1%2+2) (by omega) (by omega) a b _ _ hab
    · simp only [P, if_neg (show a.1%2+2 ≠ 0 by omega), if_neg (show a.1%2+2 ≠ 1 by omega)]
      exact ⟨hx,hy,ha,by omega⟩
    · simp only [P, if_neg (show a.1%2+2 ≠ 0 by omega), if_neg (show a.1%2+2 ≠ 1 by omega)]
      exact ⟨hx',hy',hb,by omega⟩
  obtain ⟨G,hiG,hG,eG⟩ := ok
  let c := (2*n-1)^2+(4*n-1)
  obtain ⟨hc,hbefore⟩ := grid_facts.2.2 n hn
  have hlt : c < (2*n+1)^2 := (grid_facts.2.1 c n).2 (by
    dsimp only [c]
    rw [hc]
    simp)
  have he := hmin _ ((spiral_iff G).2 ⟨hiG,hG⟩) c (by
    intro i hi'
    have h1 := hbefore i hi'
    have h2 := (grid_facts.2.1 i n).1 (hi'.trans hlt)
    rw [eG _ (by simp only [abs_neg,d,r]; omega), old _ h1])
  have hr : |r|+|r| ≤ d := by simp only [d,r,abs_of_nonneg (Int.natCast_nonneg n)]; omega
  dsimp only [c] at he
  rw [hc] at he
  simp only [neg_neg] at he
  rw [eG (r,r) hr,center] at he
  change priority (F (r,r)) ≤ priority z at he
  simp only [priority] at he
  rw [← Int.natCast_natAbs] at hv hz
  split_ifs at he <;> omega

/-- For each fixed width, a positive upper density of dyadic-block radii
place the alternating odd-record sum in a gap among the old labels. -/
def H1 : Prop :=
  ∀ F : ℤ × ℤ → ℤ,
  let a := fun i => F (-(spiralCell i).1,(spiralCell i).2)
  IsSumSpiral a →
  (∀ b : ℕ → ℤ, IsSumSpiral b → ∀ n : ℕ,
    (∀ i < n, a i = b i) → priority (a n) ≤ priority (b n)) →
  let T := Nat.rec (motive := fun _ => ℤ) (F (0,0)+F (-1,1))
    (fun j t => F (j,(j:ℤ)+1)-t)
  ∀ m : ℕ, ∃ k : ℕ, ∀ L : ℕ, ∃ R ≥ L, ∃ S : Finset ℕ, R < k*S.card ∧
    ∀ r ∈ S, R < r ∧ r ≤ 2*R ∧
      ∀ u : ℤ × ℤ, |u.1|+|u.2| ≤ 2*(r:ℤ) → u.1+u.2 < 2*(r:ℤ) →
        (m:ℤ) < |T r - F u|

/-- Away from a zero-density set of radii, adjacent intercepts in four sorted lists
are separated by more than m times their slope difference. Lists 0 and 1 are the
active edge and the diamond without its two distinguished sites. Lists 2 and 3
are the parity classes of the next open edge. -/
def H2 : Prop :=
  ∀ F : ℤ × ℤ → ℤ,
  let a := fun i => F (-(spiralCell i).1,(spiralCell i).2)
  IsSumSpiral a →
  (∀ b : ℕ → ℤ, IsSumSpiral b → ∀ n : ℕ,
    (∀ i < n, a i = b i) → priority (a n) ≤ priority (b n)) →
  ∀ m k : ℕ, ∃ L : ℕ, ∀ R ≥ L, ∃ E : Finset ℕ, k*E.card ≤ R ∧
    ∀ n : ℕ, R < n → n ≤ 2*R → n ∉ E →
      let r : ℤ := n
      let d := 2*r
      let s (u : ℤ × ℤ) : ℤ :=
        (if u.1%2 = r%2 then 1 else -1) *
          (if u.1+u.2 = d then 1 else if u.1+u.2 = d+1 then -u.1 else 0)
      let Y (u : ℤ × ℤ) := F u - F (r,r)*s u
      ∀ j : ℤ, 0 ≤ j → j ≤ 3 →
        let P (u : ℤ × ℤ) :=
          if j = 0 then |u.1|+|u.2| ≤ d ∧ u.1+u.2 = d
          else if j = 1 then |u.1|+|u.2| ≤ d ∧ u ≠ (r,r) ∧ u ≠ (r-1,r+1)
          else 0 < u.1 ∧ 0 < u.2 ∧ u.1+u.2 = d+1 ∧ u.1%2 = j%2
        ∀ a b, P a → P b → a ≠ b → Y a ≤ Y b →
          (∀ w, P w → Y a < Y w → Y w < Y b → False) →
          (m:ℤ)*|s a - s b| < Y b - Y a

/-- No growth estimate for the actual corner values is needed. -/
theorem select_radius (F : ℤ × ℤ → ℤ) (hi : Function.Injective F)
    (m : ℕ) (S E : Finset ℕ) (h : E.card + 2*m + 1 < S.card) :
    ∃ n ∈ S, n ∉ E ∧ (m:ℤ) < |F (n,n)| := by
  by_contra! hbad
  have hh : (S \ E).card ≤ (Icc (-(m:ℤ)) (m:ℤ)).card := by
    apply card_le_card_of_injOn (fun n : ℕ => F (n,n))
    · intro n hn
      obtain ⟨hs,he⟩ := mem_sdiff.mp hn
      exact mem_Icc.mpr (abs_le.mp (hbad n hs he))
    intro i _ j _ he
    exact Int.ofNat_inj.mp (congrArg Prod.fst (hi he))
  rw [Int.card_Icc] at hh
  have := le_card_sdiff E S
  omega

/-- Each symmetric interval is covered simultaneously inside a finite spiral prefix. -/
theorem quantitative (h1 : H1) (h2 : H2) (F : ℤ × ℤ → ℤ)
    (hs : IsSumSpiral (fun i => F (-(spiralCell i).1,(spiralCell i).2)))
    (hmin : ∀ b : ℕ → ℤ, IsSumSpiral b → ∀ n : ℕ,
      (∀ i < n, F (-(spiralCell i).1,(spiralCell i).2) = b i) →
        priority (F (-(spiralCell n).1,(spiralCell n).2)) ≤ priority (b n))
    (m J : ℕ) :
    ∃ R ≥ J, ∀ z : ℤ, |z| ≤ m → ∃ i < (8*R+1)^2, F (-(spiralCell i).1,(spiralCell i).2) = z := by
  obtain ⟨hi,hf⟩ := (spiral_iff F).1 hs
  obtain ⟨k,hk⟩ := h1 F hs hmin m
  obtain ⟨L,hL⟩ := h2 F hs hmin m (2*k)
  obtain ⟨R,hR,S,hS,hgood⟩ := hk (L+J+2*k*(2*m+1))
  obtain ⟨E,hE,hsep⟩ := hL R (by omega)
  have size : E.card + 2*m + 1 < S.card := by
    by_contra! h
    have H := Nat.mul_le_mul_left (2*k) h
    rw [show E.card + 2*m + 1 = E.card + (2*m+1) by omega, mul_add, mul_assoc 2 k S.card] at H
    omega
  obtain ⟨n,hn,ne,hv⟩ := select_radius F hi m S E size
  obtain ⟨hn₁,hn₂,hgap⟩ := hgood n hn
  have hg (u : ℤ × ℤ) (hu : |u.1|+|u.2| ≤ 2*(n:ℤ)) (ht : u.1+u.2 < 2*(n:ℤ)) :
      (m:ℤ) < |F (n,n) + F ((n:ℤ)-1,(n:ℤ)+1) - F u| := by
    rw [← alternating F hf n]
    exact hgap u hu ht
  refine ⟨R,by omega,?_⟩
  intro z hz
  obtain ⟨u,hu,-,he⟩ := cover_at F hs hmin m n (by omega) hv hg (hsep n hn₁ hn₂ ne) z hz
  obtain ⟨i,hi'⟩ := grid_facts.1.2 (-u.1,u.2)
  refine ⟨i, ?_, by simpa only [hi',neg_neg] using he⟩
  rw [show 8*R+1=2*(4*R)+1 by omega, grid_facts.2.1, hi']
  simp only [abs_eq_max_neg] at hu ⊢
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a358337.main := by
  intro h1 h2
  obtain ⟨F,hs,hmin⟩ := canonical
  refine ⟨_,hs,hmin,?_⟩
  intro z
  obtain ⟨R,-,hR⟩ := quantitative h1 h2 F hs hmin z.natAbs 0
  obtain ⟨i,-,hi⟩ := hR z (by rw [Int.natCast_natAbs])
  exact ⟨i,hi⟩

end OMA.R_oeis_a358337_R2
