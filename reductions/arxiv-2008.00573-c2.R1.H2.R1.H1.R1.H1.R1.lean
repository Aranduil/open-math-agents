import OMAReductions.R_arxiv_2008_00573_c2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @Qwert-ly

namespace OMA.R_arxiv_2008_00573_c2_R1_H2_R1_H1_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ (n m e : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ) (x : Fin n) (y : Fin m),
    (∀ i, 0 < d i) → (∀ j, 0 < t j) → ∑ i, d i = 2 * e → ∑ j, t j = 2 * e → n + m < e →
    3 ≤ m → (∀ i, d i ≤ 3) → (d x = 2 ∧ 3 ≤ t y) →
    (∃ j, 8 ≤ t j) →
    (∀ (S : Finset (Fin m)) (c : Fin m → Fin m), y ∈ S →
      (∀ j, j ∉ S → c j ∉ S ∧ c (c j) = c j ∧
      (c j ≠ j → t j = 1 ∨ t j = 2) ∧
      (c j = j → t j = 6 + ∑ z ∈ univ.filter (fun z => z ∉ S ∧ c z = j ∧ z ≠ j), (6 - t z))) → e < 3 * m + 20 * S.card) →
    ∃ (V : Fin e → Bool → Fin n) (F : Fin e → Bool → Fin m),
      (∀ i, (univ.filter fun s : Fin e × Bool => V s.1 s.2 = i).card = d i) ∧
      (∀ j, (univ.filter fun s : Fin e × Bool => F s.1 s.2 = j).card = t j) ∧
      (∀ i j, Even (univ.filter fun s : Fin e × Bool × Bool =>
        V s.1 s.2.1 = i ∧ F s.1 s.2.2 = j).card) ∧
      (∀ g : Fin n → Fin m → Bool, (∀ k b, g (V k b) (F k false) = g (V k b) (F k true)) →
        ∀ k b c k' b' c', V k b = V k' b' → g (V k b) (F k c) = g (V k' b') (F k' c')) ∧
      (∀ g : Fin n → Fin m → Bool, (∀ k c, g (V k false) (F k c) = g (V k true) (F k c)) →
        ∀ k b c k' b' c', F k c = F k' c' → g (V k b) (F k c) = g (V k' b') (F k' c')) ∧
      (∀ (a : Fin n → Bool) (b : Fin m → Bool), (∀ k p q, a (V k p) = b (F k q)) →
        ∀ k k', a (V k false) = a (V k' false)) ∧
      ∃ k b c, V k b = x ∧ F k c = y

def H2 : Prop :=
  ∀ (n m e : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ) (x : Fin n) (y : Fin m),
    (∀ i, 0 < d i) → (∀ j, 0 < t j) → ∑ i, d i = 2 * e → ∑ j, t j = 2 * e → n + m < e →
    3 ≤ m → (∀ i, d i ≤ 3) → (d x = 3 ∧ 2 ≤ t y ∧ t y ≤ 5) →
    (∃ j, 8 ≤ t j) →
    ¬ List.Perm (univ.toList.map t) [4,10,10] →
    (∀ (S : Finset (Fin m)) (c : Fin m → Fin m), y ∈ S →
      (∀ j, j ∉ S → c j ∉ S ∧ c (c j) = c j ∧
      (c j ≠ j → t j = 1 ∨ t j = 2) ∧
      (c j = j → t j = 6 + ∑ z ∈ univ.filter (fun z => z ∉ S ∧ c z = j ∧ z ≠ j), (6 - t z))) → e < 3 * m + 20 * S.card) →
    ∃ (V : Fin e → Bool → Fin n) (F : Fin e → Bool → Fin m),
      (∀ i, (univ.filter fun s : Fin e × Bool => V s.1 s.2 = i).card = d i) ∧
      (∀ j, (univ.filter fun s : Fin e × Bool => F s.1 s.2 = j).card = t j) ∧
      (∀ i j, Even (univ.filter fun s : Fin e × Bool × Bool =>
        V s.1 s.2.1 = i ∧ F s.1 s.2.2 = j).card) ∧
      (∀ g : Fin n → Fin m → Bool, (∀ k b, g (V k b) (F k false) = g (V k b) (F k true)) →
        ∀ k b c k' b' c', V k b = V k' b' → g (V k b) (F k c) = g (V k' b') (F k' c')) ∧
      (∀ g : Fin n → Fin m → Bool, (∀ k c, g (V k false) (F k c) = g (V k true) (F k c)) →
        ∀ k b c k' b' c', F k c = F k' c' → g (V k b) (F k c) = g (V k' b') (F k' c')) ∧
      (∀ (a : Fin n → Bool) (b : Fin m → Bool), (∀ k p q, a (V k p) = b (F k q)) →
        ∀ k k', a (V k false) = a (V k' false)) ∧
      ∃ k b c, V k b = x ∧ F k c = y

/- The two open cases distinguish the required digon from the required triangle.
The rest of the proof uses ports on loops. The walk and closing arguments are
adapted from the sibling construction by @Qwert-ly. -/
section
open Classical
variable {n m : ℕ}

private def h {α : Type} [DecidableEq α] (i j : α) : ℕ := if i = j then 1 else 0
private def wt {α : Type} [DecidableEq α] (p : α × α) (i : α) := h p.1 i + h p.2 i
private def vx (L : List ((Fin n × Fin n) × (Fin m × Fin m))) (i : (Fin n)) := (L.map fun e => wt e.1 i).sum
private def fy (L : List ((Fin n × Fin n) × (Fin m × Fin m))) (j : (Fin m)) := (L.map fun e => wt e.2 j).sum
private def xy (L : List ((Fin n × Fin n) × (Fin m × Fin m))) (i : (Fin n)) (j : (Fin m)) := (L.map fun e => wt e.1 i * wt e.2 j).sum
private def vol (d : (Fin n) → ℕ) (s : List (Fin n)) (i : (Fin n)) := (s.map fun v => d v * h v i).sum
private def C (L : List ((Fin n × Fin n) × (Fin m × Fin m))) (i : (Fin n)) (j : (Fin m)) :=
  ∃ e ∈ L, (e.1.1 = i ∨ e.1.2 = i) ∧ (e.2.1 = j ∨ e.2.2 = j)
private def Lo (L : List ((Fin n × Fin n) × (Fin m × Fin m))) (j : (Fin m)) := ∃ e ∈ L, e.2.1 = j ∧ e.2.2 = j
private def Row (L : List ((Fin n × Fin n) × (Fin m × Fin m))) (g : (Fin n) → (Fin m) → Bool) :=
  ∀ e ∈ L, g e.1.1 e.2.1 = g e.1.1 e.2.2 ∧ g e.1.2 e.2.1 = g e.1.2 e.2.2
private def Col (L : List ((Fin n × Fin n) × (Fin m × Fin m))) (g : (Fin n) → (Fin m) → Bool) :=
  ∀ e ∈ L, g e.1.1 e.2.1 = g e.1.2 e.2.1 ∧ g e.1.1 e.2.2 = g e.1.2 e.2.2
private def ConstR (Q : (Fin n) → (Fin m) → Prop) (g : (Fin n) → (Fin m) → Bool) (i : (Fin n)) :=
  ∃ b, ∀ j, Q i j → g i j = b
private def ConstC (Q : (Fin n) → (Fin m) → Prop) (g : (Fin n) → (Fin m) → Bool) (j : (Fin m)) :=
  ∃ b, ∀ i, Q i j → g i j = b
private def Link (Q : (Fin n) → (Fin m) → Prop) :=
  ∀ (a : (Fin n) → Bool) (b : (Fin m) → Bool), (∀ i j, Q i j → a i = b j) →
    ∃ z, ∀ i j, Q i j → a i = z
private def Ends (L : List ((Fin n × Fin n) × (Fin m × Fin m))) (u : (Fin n)) (A : (Fin m)) (v : (Fin n)) (B : (Fin m)) (i : (Fin n)) (j : (Fin m)) :=
  C L i j ∨ u = i ∧ A = j ∨ v = i ∧ B = j

variable (d : (Fin n) → ℕ) (D : ℕ) (Y : (Fin m))

private structure Local (A B : (Fin m)) (s : List (Fin n)) (t : (Fin m) → ℕ) (P : Prop)
    (L : List ((Fin n × Fin n) × (Fin m × Fin m))) (u v : (Fin n)) : Prop where
  dv : ∀ i, vx L i + h u i + h v i = vol d s i
  df : ∀ j, fy L j + h A j + h B j = t j
  parity : ∀ i j, Even (xy L i j)
  inside : ∀ i j, Ends L u A v B i j → i ∈ s ∧ 0 < t j
  row : ∀ g, Row L g → ∀ i, ConstR (Ends L u A v B) g i
  col : ∀ g, Col L g → ∀ j, ConstC (Ends L u A v B) g j
  link : Link (Ends L u A v B)
  mark : P → ∃ i, d i = D ∧ Ends L u A v B i Y

private def Tile (A B : (Fin m)) (w : List ℕ) (t : (Fin m) → ℕ) (P : Prop) :=
  ∀ s : List (Fin n), s.Nodup → s.map d = w → ∃ L u v, Local d D Y A B s t P L u v

private inductive Walk (d : Fin n → ℕ) (D : ℕ) (Y : Fin m) : (Fin m) → (Fin m) → List ℕ → ((Fin m) → ℕ) → Prop → ((Fin m) → Prop) → Prop
  | stop {A w} {t : Fin m → ℕ} {P : Prop} {R : Fin m → Prop} (hw : w = []) (ht : ∀ j, t j = 0) (hp : ¬ P)
      (hr : ∀ j, R j → j = A) : Walk d D Y A A w t P R
  | step {A B Z w w' t t' P P' R'} {T : Fin m → ℕ} {Q : Prop} {R : Fin m → Prop}
      (tile : Tile d D Y A B w t P)
      (ends : ∀ j, A = j ∨ B = j → 0 < t j)
      (rest : Walk d D Y B Z w' t' P' R')
      (apart : ∀ j, 0 < t j → 0 < t' j ∨ Z = j ∨ B = j → j = B)
      (add : ∀ j, T j = t j + t' j)
      (mark : Q → P ∨ P') (touch : ∀ j, R j → j = A ∨ R' j) :
      Walk d D Y A Z (w ++ w') T Q R

private structure Run (A Z : (Fin m)) (s : List (Fin n)) (t : (Fin m) → ℕ) (P : Prop) (R : (Fin m) → Prop)
    (l r : (Fin n)) (L : List ((Fin n × Fin n) × (Fin m × Fin m))) : Prop where
  dv : ∀ i, vx L i = vol d s i + h l i + h r i
  df : ∀ j, fy L j = t j + h A j + h Z j
  parity : ∀ i j, Even (xy L i j)
  inside : ∀ i j, C L i j → (i ∈ s ∨ l = i ∧ A = j ∨ r = i ∧ Z = j) ∧
    (0 < t j ∨ Z = j ∨ A = j)
  left : C L l A
  right : C L r Z
  row : ∀ g, Row L g → ∀ i ∈ s, ConstR (C L) g i
  col : ∀ g, Col L g → ∀ j, ConstC (C L) g j
  link : Link (C L)
  mark : P → ∃ i, d i = D ∧ C L i Y
  spare : ∀ j, R j → Lo L j

private theorem catC (L K : List ((Fin n × Fin n) × (Fin m × Fin m))) (i : (Fin n)) (j : (Fin m)) : C (L ++ K) i j ↔ C L i j ∨ C K i j := by
  simp only [C, List.mem_append]
  grind
private theorem edgeC (e : ((Fin n × Fin n) × (Fin m × Fin m))) (K : List ((Fin n × Fin n) × (Fin m × Fin m))) (i : (Fin n)) (j : (Fin m)) :
    C (e :: K) i j ↔ ((e.1.1 = i ∨ e.1.2 = i) ∧ (e.2.1 = j ∨ e.2.2 = j)) ∨ C K i j := by
  simp only [C,List.mem_cons]
  grind
private theorem splitList {α β : Type} {s : List α} {f : α → β} {u v : List β}
    (he : s.map f = u ++ v) :
    ∃ a b, s = a ++ b ∧ a.map f = u ∧ b.map f = v := by
  induction u generalizing s with
  | nil => exact ⟨[],s,rfl,rfl,he⟩
  | cons x u ih =>
    cases s with
    | nil => simp at he
    | cons y s =>
      simp only [List.map_cons,List.cons_append,List.cons.injEq] at he
      obtain ⟨a,b,rfl,h1,h2⟩ := ih he.2
      exact ⟨y::a,b,rfl,by simp [he.1,h1],h2⟩

variable {d D Y}
private theorem runWalk {A Z : (Fin m)} {w : List ℕ} {t : (Fin m) → ℕ} {P : Prop} {R : (Fin m) → Prop}
    (hw : Walk d D Y A Z w t P R) :
    ∀ (s : List (Fin n)), s.Nodup → s.map d = w → ∀ l r, l ∉ s → r ∉ s →
      ∃ L, Run d D Y A Z s t P R l r L := by
  induction hw with
  | @stop A w t P R ew et ep er =>
    intro s hs he l r _ _
    have es : s = [] := by simpa [ew] using he
    subst s
    refine ⟨[((l,r),(A,A))], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [vx,wt,vol]
    · simp [fy,wt,et]
    · intro i j
      simp only [xy,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,wt]
      exact Even.mul_left ⟨_,rfl⟩ _
    · simp [C]
    · simp [C]
    · simp [C]
    · simp
    · intro g hg j
      have h0 := (hg ((l,r),(A,A)) (by simp)).1
      refine ⟨g l j,?_⟩
      simp [C] ; grind
    · unfold Link
      intro a b hab
      refine ⟨b A,?_⟩
      simp [C] at hab ⊢ ; grind
    · exact fun hp => (ep hp).elim
    · intro j hj
      rw [er j hj]
      simp [Lo]
  | @step A B Z w w' t t' P P' R' T Q R tile ends rest apart add mark touch ih =>
    intro s hs he l r hl hr
    obtain ⟨a,b,rfl,ea,eb⟩ := splitList he
    rw [List.nodup_append'] at hs
    simp only [List.mem_append,not_or] at hl hr
    obtain ⟨L,u,v,U⟩ := tile a hs.1 ea
    have hu := (U.inside u A (.inr (.inl ⟨rfl,rfl⟩))).1
    have hv := (U.inside v B (.inr (.inr ⟨rfl,rfl⟩))).1
    obtain ⟨K,H⟩ := ih b hs.2.1 eb v r (hs.2.2 hv) hr.2
    let M := ((l,u),(A,A)) :: (L ++ K)
    let J := Ends L u A v B
    have ju : J u A := .inr (.inl ⟨rfl,rfl⟩)
    have jv : J v B := .inr (.inr ⟨rfl,rfl⟩)
    have cm (i j) : C M i j ↔ l = i ∧ A = j ∨ J i j ∨ C K i j := by
      simp only [M,edgeC,catC,J,Ends]
      have := H.left
      grind
    have sub (i j) (hij : J i j) : C M i j := (cm i j).mpr (.inr (.inl hij))
    have sk (i j) (hij : C K i j) : C M i j := (cm i j).mpr (.inr (.inr hij))
    refine ⟨M,?_,?_,?_,?_,(cm _ _).mpr (.inl ⟨rfl,rfl⟩),sk _ _ H.right,?_,?_,?_,?_,?_⟩
    · intro i
      have h1 := U.dv i
      have h2 := H.dv i
      simp only [M,vx,vol,wt,List.map_cons,List.sum_cons,List.map_append,List.sum_append] at h1 h2 ⊢
      omega
    · intro j
      have h1 := U.df j
      have h2 := H.df j
      rw [add]
      simp only [M,fy,wt,List.map_cons,List.sum_cons,List.map_append,List.sum_append] at h1 h2 ⊢
      omega
    · intro i j
      obtain ⟨p,hp⟩ := U.parity i j
      obtain ⟨q,hq⟩ := H.parity i j
      refine ⟨(h l i + h u i) * h A j + p + q,?_⟩
      simp only [M,xy,wt,List.map_cons,List.sum_cons,List.map_append,List.sum_append,mul_add] at hp hq ⊢
      omega
    · intro i j hij
      rw [add]
      rcases (cm i j).mp hij with h0 | h0 | h0
      · exact ⟨.inr (.inl h0),.inr (.inr h0.2)⟩
      · have h1 := U.inside _ _ h0
        exact ⟨.inl (List.mem_append_left _ h1.1),.inl (by omega)⟩
      have h1 := H.inside _ _ h0
      have hb := (U.inside _ _ jv).2
      simp only [List.mem_append]
      grind
    · intro g hg i hi
      simp only [M,Row,List.forall_mem_cons,List.forall_mem_append] at hg
      rcases List.mem_append.mp hi with hi | hi
      · obtain ⟨z,hz⟩ := U.row g hg.2.1 i
        refine ⟨z,fun j hij => hz j ?_⟩
        rcases (cm i j).mp hij with h0 | h0 | h0
        · exact (hl.1 (h0.1.symm ▸ hi)).elim
        · exact h0
        rcases (H.inside _ _ h0).1 with h1 | ⟨rfl,rfl⟩ | h1
        · exact (hs.2.2 hi h1).elim
        · exact jv
        · exact (hr.1 (h1.1.symm ▸ hi)).elim
      obtain ⟨z,hz⟩ := H.row g hg.2.2 i hi
      refine ⟨z,fun j hij => hz j ?_⟩
      rcases (cm i j).mp hij with h0 | h0 | h0
      · exact (hl.2 (h0.1.symm ▸ hi)).elim
      · exact (hs.2.2 (U.inside _ _ h0).1 hi).elim
      exact h0
    · intro g hg j
      simp only [M,Col,List.forall_mem_cons,List.forall_mem_append] at hg
      obtain ⟨x,hx⟩ := U.col g hg.2.1 j
      obtain ⟨y,hy⟩ := H.col g hg.2.2 j
      by_cases ht : 0 < t j
      · refine ⟨x,fun i hij => ?_⟩
        rcases (cm i j).mp hij with ⟨rfl,rfl⟩ | h0 | h0
        · exact hg.1.1.trans (hx _ ju)
        · exact hx _ h0
        have he := apart j ht (H.inside _ _ h0).2
        subst j
        exact (hy _ h0).trans ((hy _ H.left).symm.trans (hx _ jv))
      refine ⟨y,fun i hij => ?_⟩
      rcases (cm i j).mp hij with ⟨rfl,rfl⟩ | h0 | h0
      · exact (ht (U.inside _ _ ju).2).elim
      · exact (ht (U.inside _ _ h0).2).elim
      exact hy _ h0
    · intro f g hg
      obtain ⟨x,hx⟩ := U.link f g (fun i j h0 => hg i j (sub i j h0))
      obtain ⟨y,hy⟩ := H.link f g (fun i j h0 => hg i j (sk i j h0))
      refine ⟨x,fun i j hij => ?_⟩
      rcases (cm i j).mp hij with h0 | h0 | h0
      · rw [hg _ _ hij,← h0.2,← hg _ _ (sub _ _ ju),hx _ _ ju]
      · exact hx _ _ h0
      exact (hy _ _ h0).trans ((hy _ _ H.left).symm.trans (hx _ _ jv))
    · intro hq
      rcases mark hq with hp | hp
      · obtain ⟨i,hi,hj⟩ := U.mark hp
        exact ⟨i,hi,sub _ _ hj⟩
      obtain ⟨i,hi,hj⟩ := H.mark hp
      exact ⟨i,hi,sk _ _ hj⟩
    · intro j hj
      rcases touch j hj with rfl | hj
      · exact ⟨_,List.mem_cons_self,rfl,rfl⟩
      obtain ⟨e,he,h1,h2⟩ := H.spare j hj
      exact ⟨e,List.mem_cons_of_mem _ (List.mem_append_right _ he),h1,h2⟩

private def Bill (w : List ℕ) (a b c : ℕ) :=
  (∀ k ∈ w, k = 1 ∨ k = 2 ∨ k = 3) ∧ w.count 1 = a ∧ w.count 2 = b ∧ w.count 3 = a + 2*c

private def Bit (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) (a b c : ℕ) (t : Fin m → ℕ) (P : Prop) :=
  (∀ j, A = j ∨ B = j → 0 < t j) ∧ ∃ w, Bill w a b c ∧ Tile d D Y A B w t P

private def Path (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) (a b c : ℕ) (t : Fin m → ℕ) (P : Prop)
    (R : Fin m → Prop) :=
  ∃ w, Bill w a b c ∧ Walk d D Y A B w t P R

variable {A B Z : Fin m} {a b c a' b' c' : ℕ} {t u : Fin m → ℕ} {P Q : Prop} {R : Fin m → Prop}

private theorem billAdd {w v : List ℕ} (hw : Bill w a b c) (hv : Bill v a' b' c') :
    Bill (w ++ v) (a+a') (b+b') (c+c') := by
  unfold Bill at *
  simp only [List.forall_mem_append,List.count_append]
  exact ⟨⟨hw.1,hv.1⟩,by omega,by omega,by omega⟩

private theorem pre {T : Fin m → ℕ} {G : Prop} {S : Fin m → Prop}
    (piece : Bit d D Y A B a b c t P) (path : Path d D Y B Z a' b' c' u Q R)
    (apart : ∀ j, 0 < t j → 0 < u j ∨ Z = j ∨ B = j → j = B)
    (add : ∀ j, T j = t j + u j) (mark : G → P ∨ Q) (touch : ∀ j, S j → j = A ∨ R j) :
    Path d D Y A Z (a+a') (b+b') (c+c') T G S := by
  obtain ⟨ends,w,hb,ht⟩ := piece
  obtain ⟨v,hv,hw⟩ := path
  exact ⟨_,billAdd hb hv,.step ht ends hw apart add mark touch⟩

private def pay (A B : Fin m) (r s : ℕ) (j : Fin m) := r * h A j + s * h B j

private theorem flat {α : Type} {p : α → Prop} {g : α → Bool}
    (hc : ∀ i j, p i → p j → g i = g j) : ∃ z, ∀ i, p i → g i = z := by
  by_cases he : ∃ i, p i
  · obtain ⟨i,hi⟩ := he
    exact ⟨g i,fun j hj => hc j i hj hi⟩
  exact ⟨false,fun i hi => (he ⟨i,hi⟩).elim⟩

private theorem brbase (d : Fin n → ℕ) (D : ℕ) (Y A B : Fin m) :
    Bit d D Y A B 0 0 1 (pay A B 3 3) False := by
  refine ⟨?_,[3,3],by refine ⟨?_,by decide⟩; simp [],?_⟩
  · intro j hj
    simp only [pay,h] ; split_ifs <;> grind (splits := 64)
  intro s hs he
  rcases s with _ | ⟨x0,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  rcases s with _ | ⟨x1,s⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq] at he
  have es : s = [] := by simpa using he.2.2
  subst s
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false] at hs
  let L : List ((Fin n × Fin n) × (Fin m × Fin m)) := [((x0,x1),(A,B)),((x1,x0),(A,B))]
  have eq (i j) : Ends L x0 A x1 B i j ↔ (x0 = i ∧ (A = j ∨ B = j)) ∨ (x1 = i ∧ (A = j ∨ B = j)) := by
    simp only [Ends,C,L] ; simp
    ; grind (splits := 64)
  refine ⟨L,x0,x1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp [vx,L,wt,vol,he.1,he.2.1]
    ; omega
  · intro j
    simp [fy,L,wt,pay]
    ; omega
  · intro i j
    simp only [xy,L,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,wt,add_mul,mul_add]
    rw [Nat.even_iff]
    omega
  · intro i j hij
    rw [eq] at hij
    simp only [pay,h,List.mem_cons,List.not_mem_nil]
    ; split_ifs <;> grind (splits := 64)
  · intro g hg i
    simp only [Row,L,List.forall_mem_cons] at hg
    unfold ConstR
    apply flat
    intro j k hj hk
    rw [eq] at hj hk
    grind (splits := 64)
  · intro g hg j
    simp only [Col,L,List.forall_mem_cons] at hg
    refine ⟨g x0 j, fun i hi => ?_⟩
    rw [eq] at hi
    grind (splits := 64)
  · intro f g hg
    refine ⟨g A,fun i j hij => ?_⟩
    rw [eq] at hij
    have h0A := hg x0 A ((eq _ _).mpr (by simp))
    have h0B := hg x0 B ((eq _ _).mpr (by simp))
    have h1A := hg x1 A ((eq _ _).mpr (by simp))
    have h1B := hg x1 B ((eq _ _).mpr (by simp))
    grind (splits := 64)
  · exact False.elim

private def Cap (d : Fin n → ℕ) (D : ℕ) (Y A : Fin m) (a b c : ℕ) (t : Fin m → ℕ)
    (P : Prop) (S : Fin m → Prop) :=
  ∃ Z k f R, k + 1 = c ∧ Path d D Y A Z a b k f P R ∧
    (∀ j, t j = f j + 3*h A j + 3*h Z j) ∧ (∀ j, S j → R j)

private def Done (d : Fin n → ℕ) (D : ℕ) (Y : Fin m) (a b c : ℕ) (t : Fin m → ℕ)
    (P : Prop) (S : Fin m → Prop) := ∃ A, Cap d D Y A a b c t P S

variable {S T : Fin m → Prop} {f : Fin m → ℕ} {i k l : ℕ} {G : Prop}

private theorem matchBill {s w : List ℕ} (h1 : Bill s a b c) (h2 : Bill w a b c) :
    List.Perm s w := by
  rw [List.perm_iff_count]
  intro k
  by_cases hk : k = 1 ∨ k = 2 ∨ k = 3
  · rcases hk with rfl | rfl | rfl <;> unfold Bill at * <;> omega
  have hs : k ∉ s := fun h0 => hk (h1.1 k h0)
  have hw : k ∉ w := fun h0 => hk (h2.1 k h0)
  simp [List.count_eq_zero_of_not_mem hs,List.count_eq_zero_of_not_mem hw]

private theorem close {s : List (Fin n)} (bill : Bill (s.map d) a b c) (sn : s.Nodup)
    (vs : ∀ i, vol d s i = d i)
    (done : Done d D Y a b c t True S) :
    ∃ L : List ((Fin n × Fin n) × (Fin m × Fin m)),
      (∀ i, vx L i = d i) ∧ (∀ j, fy L j = t j) ∧ (∀ i j, Even (xy L i j)) ∧
      (∀ g, Row L g → ∀ i, ConstR (C L) g i) ∧
      (∀ g, Col L g → ∀ j, ConstC (C L) g j) ∧ Link (C L) ∧
      (∃ i, d i = D ∧ C L i Y) ∧ ∀ j, S j → Lo L j := by
  obtain ⟨A,Z,k,f,R,hk,⟨w,bw,walk⟩,eq,touch⟩ := done
  obtain ⟨_,z,bz,tile⟩ := brbase d D Y A Z
  have bb := billAdd bz bw
  rw [Nat.zero_add,Nat.zero_add,Nat.add_comm 1,hk] at bb
  have pe := matchBill bb bill
  have ex : Relation.Comp (fun l r => l = List.map d r) List.Perm (z ++ w) s := by
    rw [List.eq_map_comp_perm]
    exact pe
  obtain ⟨s',es,ps⟩ := ex
  obtain ⟨p,q,rfl,ep,eq'⟩ := splitList es.symm
  have nod := ps.nodup_iff.mpr sn
  rw [List.nodup_append'] at nod
  obtain ⟨L,u,v,H⟩ := tile p nod.1 ep
  let J := Ends L u A v Z
  have ju : J u A := .inr (.inl ⟨rfl,rfl⟩)
  have jv : J v Z := .inr (.inr ⟨rfl,rfl⟩)
  have hu := (H.inside _ _ ju).1
  have hv := (H.inside _ _ jv).1
  obtain ⟨K,W⟩ := runWalk walk q nod.2.1 eq' u v (nod.2.2 hu) (nod.2.2 hv)
  have cm (i j) : C (L ++ K) i j ↔ J i j ∨ C K i j := by
    rw [catC]
    have := W.left
    have := W.right
    unfold J Ends
    grind
  refine ⟨L ++ K,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    have hs : vol d (p ++ q) i = d i :=
      ((ps.map (fun v => d v * h v i)).sum_eq).trans (vs i)
    have h1 := H.dv i
    have h2 := W.dv i
    simp only [vx,vol,List.map_append,List.sum_append] at h1 h2 hs ⊢
    omega
  · intro j
    have h1 := H.df j
    have h2 := W.df j
    rw [eq]
    simp only [fy,pay,List.map_append,List.sum_append] at h1 h2 ⊢
    omega
  · intro i j
    simpa only [xy,List.map_append,List.sum_append] using (H.parity i j).add (W.parity i j)
  · intro g hg i
    simp only [Row,List.forall_mem_append] at hg
    by_cases hi : i ∈ q
    · obtain ⟨b,hb⟩ := W.row g hg.2 i hi
      refine ⟨b,fun j hj => hb _ ?_⟩
      exact ((cm i j).mp hj).resolve_left fun h0 => nod.2.2 (H.inside _ _ h0).1 hi
    obtain ⟨b,hb⟩ := H.row g hg.1 i
    refine ⟨b,fun j hj => hb _ ?_⟩
    rcases (cm i j).mp hj with h0 | h0
    · exact h0
    exact .inr (((W.inside _ _ h0).1).resolve_left hi)
  · intro g hg j
    simp only [Col,List.forall_mem_append] at hg
    obtain ⟨b,hb⟩ := W.col g hg.2 j
    obtain ⟨x,hx⟩ := H.col g hg.1 j
    refine ⟨b,fun i hi => ?_⟩
    rcases (cm i j).mp hi with h0 | h0
    · have hj := (H.inside _ _ h0).2
      by_cases ha : A = j
      · subst j
        exact (hx i h0).trans ((hx u ju).symm.trans (hb u W.left))
      have hz : Z = j := by by_contra hz; simp [pay,h,ha,hz] at hj
      subst j
      exact (hx i h0).trans ((hx v jv).symm.trans (hb v W.right))
    exact hb i h0
  · intro a b hab
    obtain ⟨x,hx⟩ := W.link a b (fun i j h0 => hab i j ((cm _ _).mpr (.inr h0)))
    obtain ⟨y,hy⟩ := H.link a b (fun i j h0 => hab i j ((cm _ _).mpr (.inl h0)))
    refine ⟨x,fun i j hij => ?_⟩
    rcases (cm i j).mp hij with h0 | h0
    · exact (hy _ _ h0).trans ((hy _ _ ju).symm.trans (hx _ _ W.left))
    exact hx _ _ h0
  · obtain ⟨i,hi,hj⟩ := W.mark trivial
    exact ⟨i,hi,(cm _ _).mpr (.inr hj)⟩
  intro j hj
  obtain ⟨e,he,h1,h2⟩ := W.spare j (touch j hj)
  exact ⟨e,List.mem_append_right _ he,h1,h2⟩

-- List conversion adapted from the staged reduction by @PythonProgrammer77.
private def Packed {n m : ℕ} (e : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ)
    (x : Fin n) (y : Fin m) (S : Fin m → Prop) :=
    ∃ (V : Fin e → Bool → Fin n) (F : Fin e → Bool → Fin m),
      (∀ i, (univ.filter fun s : Fin e × Bool => V s.1 s.2 = i).card = d i) ∧
      (∀ j, (univ.filter fun s : Fin e × Bool => F s.1 s.2 = j).card = t j) ∧
      (∀ i j, Even (univ.filter fun s : Fin e × Bool × Bool =>
        V s.1 s.2.1 = i ∧ F s.1 s.2.2 = j).card) ∧
      (∀ g : Fin n → Fin m → Bool, (∀ k b, g (V k b) (F k false) = g (V k b) (F k true)) →
        ∀ k b c k' b' c', V k b = V k' b' → g (V k b) (F k c) = g (V k' b') (F k' c')) ∧
      (∀ g : Fin n → Fin m → Bool, (∀ k c, g (V k false) (F k c) = g (V k true) (F k c)) →
        ∀ k b c k' b' c', F k c = F k' c' → g (V k b) (F k c) = g (V k' b') (F k' c')) ∧
      (∀ (a : Fin n → Bool) (b : Fin m → Bool), (∀ k p q, a (V k p) = b (F k q)) →
        ∀ k k', a (V k false) = a (V k' false)) ∧
      (∃ k b c, V k b = x ∧ F k c = y) ∧ ∀ j, S j → ∃ k, F k false = j ∧ F k true = j

private theorem sum_fin_eq_list_map_sum {α : Type} (L : List α) (f : α → ℕ) :
    (∑ k : Fin L.length, f (L.get k)) = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    exact Fin.sum_univ_succ (fun k : Fin (a :: t).length => f ((a :: t).get k))

private theorem card_filter_prod_bool {e : ℕ} {α : Type} [DecidableEq α]
    (V : Fin e → Bool → α) (i : α) :
    (univ.filter fun s : Fin e × Bool => V s.1 s.2 = i).card =
      ∑ k : Fin e, ((if V k false = i then 1 else 0) + (if V k true = i then 1 else 0)) := by
  simp only [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]

private theorem card_filter_prod_bool_bool {e : ℕ} {α β : Type} [DecidableEq α] [DecidableEq β]
    (V : Fin e → Bool → α) (F : Fin e → Bool → β) (i : α) (j : β) :
    (univ.filter fun s : Fin e × Bool × Bool => V s.1 s.2.1 = i ∧ F s.1 s.2.2 = j).card =
      ∑ k : Fin e,
        ((if V k false = i then 1 else 0) + (if V k true = i then 1 else 0)) *
        ((if F k false = j then 1 else 0) + (if F k true = j then 1 else 0)) := by
  simp only [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h1 : V k false = i <;> by_cases h2 : V k true = i <;>
    by_cases h3 : F k false = j <;> by_cases h4 : F k true = j <;>
    simp [h1, h2, h3, h4]

private theorem des_of_list {n m e : ℕ} {d : Fin n → ℕ} {t : Fin m → ℕ} {x : Fin n} {y : Fin m}
    (L : List ((Fin n × Fin n) × (Fin m × Fin m))) (C : Fin n → Fin m → Prop)
    (hlen : L.length = e)
    (hd : ∀ i, (L.map fun r => (if r.1.1 = i then 1 else 0) + (if r.1.2 = i then 1 else 0)).sum = d i)
    (ht : ∀ j, (L.map fun r => (if r.2.1 = j then 1 else 0) + (if r.2.2 = j then 1 else 0)).sum = t j)
    (hev : ∀ i j, Even (L.map fun r =>
      ((if r.1.1 = i then 1 else 0) + (if r.1.2 = i then 1 else 0)) *
      ((if r.2.1 = j then 1 else 0) + (if r.2.2 = j then 1 else 0))).sum)
    (hC : ∀ r ∈ L, C r.1.1 r.2.1 ∧ C r.1.1 r.2.2 ∧ C r.1.2 r.2.1 ∧ C r.1.2 r.2.2)
    (hV : ∀ g : Fin n → Fin m → Bool,
      (∀ r ∈ L, g r.1.1 r.2.1 = g r.1.1 r.2.2 ∧ g r.1.2 r.2.1 = g r.1.2 r.2.2) →
      ∀ i j j', C i j → C i j' → g i j = g i j')
    (hF : ∀ g : Fin n → Fin m → Bool,
      (∀ r ∈ L, g r.1.1 r.2.1 = g r.1.2 r.2.1 ∧ g r.1.1 r.2.2 = g r.1.2 r.2.2) →
      ∀ j i i', C i j → C i' j → g i j = g i' j)
    (hG : ∀ (a : Fin n → Bool) (b : Fin m → Bool),
      (∀ r ∈ L, a r.1.1 = b r.2.1 ∧ a r.1.1 = b r.2.2 ∧ a r.1.2 = b r.2.1 ∧ a r.1.2 = b r.2.2) →
      ∀ i j i' j', C i j → C i' j' → a i = a i')
    (hcor : ∃ r ∈ L, (r.1.1 = x ∨ r.1.2 = x) ∧ (r.2.1 = y ∨ r.2.2 = y)) :
    ∀ (S : Fin m → Prop), (∀ j, S j → Lo L j) → Packed e d t x y S := by
  intro S loop
  subst hlen
  let V : Fin L.length → Bool → Fin n := fun k b => bif b then (L.get k).1.2 else (L.get k).1.1
  let F : Fin L.length → Bool → Fin m := fun k c => bif c then (L.get k).2.2 else (L.get k).2.1
  have hCVF : ∀ k b c, C (V k b) (F k c) := by
    intro k b c
    have hm := hC (L.get k) (List.get_mem L k)
    cases b <;> cases c <;> simp only [V, F, cond_false, cond_true] <;> tauto
  refine ⟨V, F, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [card_filter_prod_bool]
    simpa [V] using (sum_fin_eq_list_map_sum L
      (fun r => (if r.1.1 = i then 1 else 0) + (if r.1.2 = i then 1 else 0))).trans (hd i)
  · intro j
    rw [card_filter_prod_bool]
    simpa [F] using (sum_fin_eq_list_map_sum L
      (fun r => (if r.2.1 = j then 1 else 0) + (if r.2.2 = j then 1 else 0))).trans (ht j)
  · intro i j
    rw [card_filter_prod_bool_bool]
    have hs := sum_fin_eq_list_map_sum L (fun r =>
      ((if r.1.1 = i then 1 else 0) + (if r.1.2 = i then 1 else 0)) *
      ((if r.2.1 = j then 1 else 0) + (if r.2.2 = j then 1 else 0)))
    change Even (∑ k : Fin L.length,
      ((if (L.get k).1.1 = i then 1 else 0) + (if (L.get k).1.2 = i then 1 else 0)) *
      ((if (L.get k).2.1 = j then 1 else 0) + (if (L.get k).2.2 = j then 1 else 0)))
    rw [hs]
    exact hev i j
  · intro g hg k b c k' b' c' hvv
    rw [hvv]
    refine hV g ?_ (V k' b') (F k c) (F k' c') (hvv ▸ hCVF k b c) (hCVF k' b' c')
    intro r hr
    obtain ⟨k0, rfl⟩ := List.mem_iff_get.mp hr
    exact ⟨by simpa [V, F] using hg k0 false, by simpa [V, F] using hg k0 true⟩
  · intro g hg k b c k' b' c' hff
    rw [hff]
    refine hF g ?_ (F k' c') (V k b) (V k' b') (hff ▸ hCVF k b c) (hCVF k' b' c')
    intro r hr
    obtain ⟨k0, rfl⟩ := List.mem_iff_get.mp hr
    exact ⟨by simpa [V, F] using hg k0 false, by simpa [V, F] using hg k0 true⟩
  · intro a b hab k k'
    refine hG a b ?_ (V k false) (F k false) (V k' false) (F k' false)
      (hCVF k false false) (hCVF k' false false)
    intro r hr
    obtain ⟨k0, rfl⟩ := List.mem_iff_get.mp hr
    exact ⟨by simpa [V, F] using hab k0 false false,
           by simpa [V, F] using hab k0 false true,
           by simpa [V, F] using hab k0 true false,
           by simpa [V, F] using hab k0 true true⟩
  · obtain ⟨r, hr, hx, hy⟩ := hcor
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hr
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact ⟨k, false, false, hx, hy⟩
    · exact ⟨k, false, true, hx, hy⟩
    · exact ⟨k, true, false, hx, hy⟩
    · exact ⟨k, true, true, hx, hy⟩

  intro j hj
  obtain ⟨r,hr,h1,h2⟩ := loop j hj
  obtain ⟨k,rfl⟩ := List.mem_iff_get.mp hr
  exact ⟨k,h1,h2⟩

private theorem pack {e : ℕ} {x : Fin n} {s : List (Fin n)}
    (bill : Bill (s.map d) a b c) (sn : s.Nodup) (vs : ∀ i, vol d s i = d i)
    (st : ∑ j, t j = 2*e) (done : Done d (d x) Y a b c t True S) :
    Packed e d t x Y S := by
  obtain ⟨L,hd,ht,par,row,col,gl,⟨i,hi,cor⟩,loops⟩ := close bill sn vs done
  have len : L.length = e := by
    have aux (M : List ((Fin n × Fin n) × (Fin m × Fin m))) :
        ∑ j, fy M j = 2*M.length := by
      induction M with
      | nil => simp [fy]
      | cons r M ih =>
        simp only [fy,List.map_cons,List.sum_cons,sum_add_distrib,List.length_cons] at ih ⊢
        rw [ih]
        simp [wt,h,sum_add_distrib]
        ; omega
    have := aux L
    simp only [ht,st] at this
    omega
  have built : Packed e d t i Y S := by
    refine des_of_list L (C L) len hd ht par ?_ ?_ ?_ ?_ cor S loops
    · intro r hr
      exact ⟨⟨r,hr,.inl rfl,.inl rfl⟩,⟨r,hr,.inl rfl,.inr rfl⟩,
        ⟨r,hr,.inr rfl,.inl rfl⟩,⟨r,hr,.inr rfl,.inr rfl⟩⟩
    · intro g hg i j k hj hk
      obtain ⟨_,hz⟩ := row g hg i
      exact (hz j hj).trans (hz k hk).symm
    · intro g hg j i k hi hk
      obtain ⟨_,hz⟩ := col g hg j
      exact (hz i hi).trans (hz k hk).symm
    · intro a b hab i j i' j' h1 h2
      have test : ∀ v w, C L v w → a v = b w := by
        rintro v w ⟨r,hr,hv,hw⟩
        have := hab r hr
        grind
      obtain ⟨_,hz⟩ := gl a b test
      exact (hz i j h1).trans (hz i' j' h2).symm
  obtain ⟨V,F,hv,hf,ev,lv,lf,lc,⟨k,p,q,h1,h2⟩,sp⟩ := built
  let σ := Equiv.swap i x
  have same (j) : d (σ j) = d j := by
    by_cases h : j = i
    · subst j; simp [σ,hi]
    by_cases h' : j = x
    · subst j; simp [σ,hi]
    rw [Equiv.swap_apply_of_ne_of_ne h h']
  refine ⟨fun k b => σ (V k b),F,?_,hf,?_,?_,?_,?_,⟨k,p,q,by simp [h1,σ],h2⟩,sp⟩
  · intro j
    obtain ⟨v,rfl⟩ := σ.surjective j
    simpa only [σ.injective.eq_iff,same] using hv v
  · intro j y
    obtain ⟨v,rfl⟩ := σ.surjective j
    simpa only [σ.injective.eq_iff] using ev v y
  · intro g hg k b c k' b' c' he
    exact lv (fun i j => g (σ i) j) hg k b c k' b' c' (σ.injective he)
  · intro g hg
    exact lf (fun i j => g (σ i) j) hg
  · intro a b hab
    exact lc (fun i => a (σ i)) b hab

private theorem inventory (w : List ℕ) (hw : ∀ i ∈ w, i = 1 ∨ i = 2 ∨ i = 3) :
    w.length = w.count 1 + w.count 2 + w.count 3 ∧
    w.sum = w.count 1 + 2*w.count 2 + 3*w.count 3 := by
  induction w with
  | nil => simp
  | cons i w ih =>
    have h1 := hw i List.mem_cons_self
    have h2 := ih (fun j hj => hw j (List.mem_cons_of_mem _ hj))
    rcases h1 with rfl | rfl | rfl <;> simp [] <;> omega

end

/- Raw records have two row indices and two face indices. A fibre lists
the opposite pairs with multiplicity, so a self-match contributes twice.
The two unpaired loop sides already have their corners on internal edges. -/
private abbrev PairN := ℕ × ℕ
private abbrev EdgeN := PairN × PairN
private def atEnd (p : PairN) (i : ℕ) : Bool := p.1 == i || p.2 == i
private def fibre (i : ℕ) : List EdgeN → List PairN
  | [] => []
  | (p,q) :: L =>
    let tail := fibre i L
    let s := if p.2 = i then q :: tail else tail
    if p.1 = i then q :: s else s

private def meets (s : List PairN) (j : ℕ) := s.any fun p => atEnd p j

private theorem atEnd_iff {p : PairN} {i : ℕ} :
    atEnd p i = true ↔ p.1 = i ∨ p.2 = i := by simp [atEnd]

private theorem fibre_mem {i : ℕ} {p : PairN} {L : List EdgeN} :
    p ∈ fibre i L ↔ ∃ e ∈ L, atEnd e.1 i = true ∧ e.2 = p := by
  induction L with
  | nil => simp [fibre]
  | cons e L ih =>
    rcases e with ⟨⟨x,y⟩,q⟩
    by_cases hx : x = i <;> by_cases hy : y = i <;>
      simp [fibre, hx, hy, ih, atEnd_iff]
    all_goals grind

private theorem meets_iff {L : List EdgeN} {i j : ℕ} :
    meets (fibre i L) j = true ↔
      ∃ e ∈ L, atEnd e.1 i = true ∧ atEnd e.2 j = true := by
  simp only [meets,List.any_eq_true,fibre_mem]
  constructor
  · rintro ⟨p, ⟨e, he, h1, rfl⟩, h2⟩
    exact ⟨e, he, h1, h2⟩
  · rintro ⟨e, he, h1, h2⟩
    exact ⟨e.2, ⟨e, he, h1, rfl⟩, h2⟩

private theorem transpose_meets {L : List EdgeN} {i j : ℕ} :
    meets (fibre j (L.map Prod.swap)) i = true ↔ meets (fibre i L) j = true := by
  simp only [meets_iff,List.mem_map]
  constructor
  · rintro ⟨_,⟨e,he,rfl⟩,a,b⟩
    exact ⟨e,he,b,a⟩
  rintro ⟨e,he,a,b⟩
  exact ⟨Prod.swap e,⟨e,he,rfl⟩,b,a⟩

private def spread (s : List PairN) (seen : List ℕ) :=
  s.foldl (fun l p => if l.contains p.1 || l.contains p.2 then p.1 :: p.2 :: l else l) seen

private def flood (s : List PairN) : ℕ → List ℕ
  | 0 => [(s.headD (0,0)).1]
  | k+1 => spread s (flood s k)

private def connected (s : List PairN) :=
  s.all fun p => (flood s 7).contains p.1 && (flood s 7).contains p.2

private theorem mono_spread (s : List PairN) (g : ℕ → Bool) (z : Bool)
    (hg : ∀ p ∈ s, g p.1 = g p.2) (l : List ℕ) (hl : ∀ i ∈ l, g i = z) :
    ∀ i ∈ spread s l, g i = z := by
  induction s generalizing l with
  | nil => exact hl
  | cons p s ih =>
    simp only [List.forall_mem_cons] at hg
    unfold spread
    rw [List.foldl_cons]
    apply ih hg.2
    split
    · rename_i h0
      simp only [Bool.or_eq_true,List.contains_iff_mem] at h0
      simp only [List.forall_mem_cons]
      grind
    exact hl

private theorem mono_fibre {s : List PairN} (hc : connected s = true)
    (g : ℕ → Bool) (hg : ∀ p ∈ s, g p.1 = g p.2) :
    ∃ z, ∀ j, meets s j = true → g j = z := by
  let z := g (s.headD (0,0)).1
  have aux (k : ℕ) : ∀ i ∈ flood s k, g i = z := by
    induction k with
    | zero => simp [flood,z]
    | succ k ih => exact mono_spread s g z hg _ ih
  refine ⟨z,fun j hj => ?_⟩
  obtain ⟨p,hp,hj⟩ := List.any_eq_true.mp hj
  have hh := List.all_eq_true.mp hc p hp
  simp only [Bool.and_eq_true,List.contains_iff_mem] at hh
  rcases atEnd_iff.mp hj with rfl | rfl
  · exact aux 7 _ hh.1
  exact aux 7 _ hh.2

private def loadAt (s : List PairN) (j : ℕ) := (s.map fun p => wt p j).sum
private def balanced (s : List PairN) :=
  s.all fun p => loadAt s p.1 % 2 == 0 && loadAt s p.2 % 2 == 0

private theorem even_load {s : List PairN} (hb : balanced s = true) (j : ℕ) :
    Even (loadAt s j) := by
  by_cases hm : meets s j = true
  · obtain ⟨p,hp,hj⟩ := List.any_eq_true.mp hm
    have hh := List.all_eq_true.mp hb p hp
    simp only [Bool.and_eq_true,beq_iff_eq] at hh
    rw [Nat.even_iff]
    rcases atEnd_iff.mp hj with rfl | rfl
    · exact hh.1
    exact hh.2
  have hz : loadAt s j = 0 := by
    clear hb
    induction s with
    | nil => rfl
    | cons p s ih =>
      simp only [meets,List.any_cons,Bool.or_eq_true,atEnd_iff,not_or] at hm
      have he := ih hm.2
      simp only [loadAt,List.map_cons,List.sum_cons,wt,h,hm.1.1,hm.1.2,if_false,
        add_zero,zero_add] at he ⊢
      exact he
  rw [hz]
  exact ⟨0, rfl⟩

private def rawHit (L : List EdgeN) (i j : ℕ) := meets (fibre i L) j
private def decode (r : ℕ) := if 10 < r then r - 10 else r
private def want (r : ℕ) := if 10 < r then 2 else 3

private def rowOK (L : List EdgeN) (w : List ℕ) (u v i : ℕ) :=
  let s := fibre i L
  (s.length + h u i + h v i == w.getD i 0) &&
    balanced s && connected s &&
    (i == 0 || L.any fun e => atEnd e.1 i && (decide (e.1.1 < i) || decide (e.1.2 < i)))

private def colOK (L : List EdgeN) (w f : List ℕ) (A B j : ℕ) :=
  let s := fibre j (L.map Prod.swap)
  let r := f.getD j 0
  (s.length + 4*h A j + 4*h B j == decode r) && connected s &&
    ((List.range w.length).any fun i => (w.getD i 0 == want r) && rawHit L i j)

private def check (L : List EdgeN) (w f : List ℕ) (u A v B : ℕ) :=
  (L.all fun e => decide (e.1.1 < w.length) && decide (e.1.2 < w.length) &&
    decide (e.2.1 < f.length) && decide (e.2.2 < f.length)) &&
  rawHit L u A && rawHit L v B &&
  (List.range w.length).all (rowOK L w u v) &&
  (List.range f.length).all (colOK L w f A B)

private structure Audit (L : List EdgeN) (w f : List ℕ) (u A v B : ℕ) : Prop where
  bounds : ∀ e ∈ L, (e.1.1 < w.length ∧ e.1.2 < w.length) ∧
    e.2.1 < f.length ∧ e.2.2 < f.length
  left : rawHit L u A = true
  right : rawHit L v B = true
  row : ∀ i, (fibre i L).length + h u i + h v i = w.getD i 0 ∧
    balanced (fibre i L) = true ∧ connected (fibre i L) = true
  col : ∀ j, (fibre j (L.map Prod.swap)).length + 4*h A j + 4*h B j = decode (f.getD j 0) ∧
    connected (fibre j (L.map Prod.swap)) = true
  mark : ∀ j, j < f.length → ∃ i, i < w.length ∧ w.getD i 0 = want (f.getD j 0) ∧
    rawHit L i j = true
  chain : ∀ g : ℕ → Bool, (∀ e ∈ L, g e.1.1 = g e.1.2) → ∀ i, i < w.length → g i = g 0

section
variable {L : List EdgeN} {w f : List ℕ} {u A v B : ℕ}

private theorem hitBounds (hb : ∀ e ∈ L, (e.1.1 < w.length ∧ e.1.2 < w.length) ∧
    e.2.1 < f.length ∧ e.2.2 < f.length) {i j} (hc : rawHit L i j = true) :
    i < w.length ∧ j < f.length := by
  obtain ⟨e,he,h1,h2⟩ := meets_iff.mp hc
  have := hb e he
  rw [atEnd_iff] at h1 h2
  grind

private theorem empty_fibre {i} (hb : ∀ e ∈ L, e.1.1 < i ∧ e.1.2 < i) :
    fibre i L = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro p hp
  obtain ⟨e,he,hh,_⟩ := fibre_mem.mp hp
  have := hb e he
  rw [atEnd_iff] at hh
  omega

private theorem audit (hc : check L w f u A v B = true) : Audit L w f u A v B := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hb,hl⟩,hr⟩,rows⟩,cols⟩ := hc
  have bd : ∀ e ∈ L, (e.1.1 < w.length ∧ e.1.2 < w.length) ∧
      e.2.1 < f.length ∧ e.2.2 < f.length := by
    intro e he
    exact ⟨(hb e he).1.1,(hb e he).1.2,(hb e he).2⟩
  have lb := hitBounds bd hl
  have rb := hitBounds bd hr
  simp only [rowOK,colOK,Bool.and_eq_true,Bool.or_eq_true,List.any_eq_true,
    List.mem_range,decide_eq_true_eq,beq_iff_eq] at rows cols
  refine ⟨bd,hl,hr,?_,?_,?_,?_⟩
  · intro i
    by_cases hi : i < w.length
    · exact ⟨(rows i hi).1.1.1,(rows i hi).1.1.2,(rows i hi).1.2⟩
    have he : fibre i L = [] := empty_fibre (by
      intro e h0
      have := bd e h0
      omega)
    rw [he,List.getD_eq_default w 0 (by omega)]
    simp [h,show u ≠ i by omega,show v ≠ i by omega,balanced,connected]
  · intro j
    by_cases hj : j < f.length
    · exact (cols j hj).1
    have he : fibre j (L.map Prod.swap) = [] := empty_fibre (by
      intro e h0
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h0
      have := bd p hp
      change p.2.1 < j ∧ p.2.2 < j
      omega)
    rw [he,List.getD_eq_default f 0 (by omega)]
    simp [h,show A ≠ j by omega,show B ≠ j by omega,decode,connected]
  · exact fun j hj => (cols j hj).2
  · intro g hg i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      rcases (rows i hi).2 with rfl | ⟨e,he,ha,hs⟩
      · rfl
      have heq := hg e he
      rw [atEnd_iff] at ha
      rcases hs with hs | hs
      · have hh := ih _ hs (by omega)
        grind
      have hh := ih _ hs (by omega)
      grind
end

variable {n m : ℕ}
private def tag (D : ℕ) (Y : Fin m) (t : Fin m → ℕ) (j : Fin m) :=
  if D = 2 ∧ j = Y then t j + 10 else t j

private def draw (r : ℕ → Fin n) (s : ℕ → Fin m) (e : EdgeN) :=
  ((r e.1.1,r e.1.2),(s e.2.1,s e.2.2))

private theorem mass {α : Type} [DecidableEq α] (l : List α) (f : α → ℕ)
    (hn : l.Nodup) (i : α) :
    (l.map fun v => f v * h v i).sum = (l.map f).getD (l.idxOf i) 0 := by
  have zero (s : List α) (hs : i ∉ s) : (s.map fun v => f v * h v i).sum = 0 := by
    induction s with
    | nil => rfl
    | cons v s ih =>
      simp only [List.mem_cons,not_or] at hs
      have he := ih hs.2
      simp only [List.map_cons,List.sum_cons,h,if_neg (Ne.symm hs.1),mul_zero,zero_add]
      exact he
  induction l with
  | nil => rfl
  | cons v l ih =>
    rw [List.nodup_cons] at hn
    by_cases hv : v = i
    · subst v
      rw [List.map_cons,List.sum_cons,zero l hn.1]
      simp [h]
    rw [List.idxOf_cons_ne l hv]
    simp only [List.map_cons,List.sum_cons,h,if_neg hv,mul_zero,zero_add]
    exact ih hn.2

private theorem indexEq {α : Type} [DecidableEq α] (l : List α) (hn : l.Nodup)
    (x : α) {k : ℕ} (hk : k < l.length) (i : α) :
    l.getD k x = i ↔ k = l.idxOf i := by
  rw [List.getD_eq_getElem l x hk]
  constructor
  · rintro rfl
    exact (hn.idxOf_getElem k hk).symm
  · intro he
    subst k
    exact List.getElem_idxOf hk

private theorem recordSums (L : List EdgeN) (r : ℕ → Fin n) (s : ℕ → Fin m)
    (i : Fin n) (j : Fin m) (k l : ℕ)
    (hb : ∀ e ∈ L, (r e.1.1 = i ↔ e.1.1 = k) ∧ (r e.1.2 = i ↔ e.1.2 = k) ∧
      (s e.2.1 = j ↔ e.2.1 = l) ∧ (s e.2.2 = j ↔ e.2.2 = l)) :
    vx (L.map (draw r s)) i = (fibre k L).length ∧
    fy (L.map (draw r s)) j = (fibre l (L.map Prod.swap)).length ∧
    xy (L.map (draw r s)) i j = loadAt (fibre k L) l := by
  induction L with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons e L ih =>
    rw [List.forall_mem_cons] at hb
    obtain ⟨hv,hf,hp⟩ := ih hb.2
    rcases e with ⟨⟨a,b⟩,c,d⟩
    obtain ⟨ha,hb,hc,hd⟩ := hb.1
    change r a = i ↔ a = k at ha
    change r b = i ↔ b = k at hb
    change s c = j ↔ c = l at hc
    change s d = j ↔ d = l at hd
    simp only [vx,fy,xy,loadAt,List.map_cons,List.sum_cons,draw,Prod.swap,fibre,
      wt,h,ha,hb,hc,hd] at hv hf hp ⊢
    by_cases h1 : a = k <;> by_cases h2 : b = k <;>
      by_cases h3 : c = l <;> by_cases h4 : d = l <;>
      simp only [h1,h2,h3,h4,eq_self,if_true,if_false,List.length_cons,List.map_cons,List.sum_cons] <;>
      omega

/- A slab omits the two closing triangles. Its face inventory includes
their charges, and its cubic inventory is short by two. -/
private def Slab (a b k : ℕ) (F : Multiset ℕ) : Prop :=
  ∀ {n m : ℕ} (d : Fin n → ℕ) (x : Fin n) (Y : Fin m) (t : Fin m → ℕ),
    (d x = 2 ∨ d x = 3) → (∀ j, 0 < t j ∧ t j ≤ 10) →
    ∀ s : List (Fin m), s.Nodup → (s.map (tag (d x) Y t) : Multiset ℕ) = F →
      ∃ A B u, Bit d (d x) Y A B a b k u (Y ∈ s) ∧
        ∀ j, vol t s j = u j + 3*h A j + 3*h B j

private theorem arrange {α : Type} {s : List α} {w : List ℕ} {f : α → ℕ}
    (he : (s.map f : Multiset ℕ) = w) :
    ∃ l, w = List.map f l ∧ List.Perm l s := by
  have ex : Relation.Comp (fun l r => l = List.map f r) List.Perm w s := by
    rw [List.eq_map_comp_perm]
    exact (Multiset.coe_eq_coe.mp he).symm
  exact ex

private theorem certify {L : List EdgeN} {w f : List ℕ} {u A v B a b k : ℕ}
    (test : check L w f u A v B = true) (bill : Bill w a b k) :
    Slab a b k f := by
  intro n m d x Y t dx ht s0 ns0 es0
  obtain ⟨s,ef,ps⟩ := arrange es0
  have ns := ps.nodup_iff.mpr ns0
  have H := audit test
  have lf : f.length = s.length := by rw [ef,List.length_map]
  let T := fun i => s.getD i Y
  have idxT {i} (hi : i < f.length) (j) : T i = j ↔ i = s.idxOf j :=
    indexEq s ns Y (lf ▸ hi) j
  have finfo (j) : vol t s0 j = decode (f.getD (s.idxOf j) 0) := by
    have hvol : vol t s0 j = vol t s j :=
      (ps.symm.map (fun z => t z * h z j)).sum_eq
    rw [hvol,vol,mass s t ns,ef]
    by_cases hj : j ∈ s
    · have hi := List.idxOf_lt_length_of_mem hj
      rw [List.getD_eq_getElem (List.map t s) 0 (by simpa using hi),
        List.getD_eq_getElem (List.map (tag (d x) Y t) s) 0 (by simpa using hi),
        List.getElem_map,List.getElem_map,List.getElem_idxOf hi]
      have := ht j
      unfold tag decode
      split_ifs <;> omega
    rw [List.idxOf_of_notMem hj,List.getD_eq_default (List.map t s) 0 (by simp),
      List.getD_eq_default (List.map (tag (d x) Y t) s) 0 (by simp)]
    rfl
  have hL := hitBounds H.bounds H.left
  have hR := hitBounds H.bounds H.right
  let U := fun j => (fibre (s.idxOf j) (L.map Prod.swap)).length + h (T A) j + h (T B) j
  have fee (j) : vol t s0 j = U j + 3*h (T A) j + 3*h (T B) j := by
    rw [finfo,← (H.col (s.idxOf j)).1]
    simp only [U,h,idxT hL.2,idxT hR.2]
    omega
  refine ⟨T A,T B,U,⟨?_,w,bill,?_⟩,fee⟩
  · rintro j (rfl | rfl) <;> unfold U <;> simp [h]
  intro r nr er
  let R := fun i => r.getD i x
  have lw : w.length = r.length := by rw [← er,List.length_map]
  have idxR {i} (hi : i < w.length) (j) : R i = j ↔ i = r.idxOf j :=
    indexEq r nr x (lw ▸ hi) j
  let M := L.map (draw R T)
  have forward {i j} (hc : rawHit L i j = true) : C M (R i) (T j) := by
    obtain ⟨e,he,h1,h2⟩ := meets_iff.mp hc
    exact ⟨_,List.mem_map.mpr ⟨e,he,rfl⟩,(atEnd_iff.mp h1).imp (congrArg R) (congrArg R),
      (atEnd_iff.mp h2).imp (congrArg T) (congrArg T)⟩
  have back {i j} (hc : Ends M (R u) (T A) (R v) (T B) i j) :
      rawHit L (r.idxOf i) (s.idxOf j) = true := by
    have hh : C M i j := by
      rcases hc with hh | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hh
      · exact forward H.left
      exact forward H.right
    obtain ⟨e,he,ha,hb⟩ := hh
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    obtain ⟨⟨h1,h2⟩,h3,h4⟩ := H.bounds p hp
    exact meets_iff.mpr ⟨p,hp,atEnd_iff.mpr (ha.imp (idxR h1 i).mp (idxR h2 i).mp),
      atEnd_iff.mpr (hb.imp (idxT h3 j).mp (idxT h4 j).mp)⟩
  have sums (i j) := recordSums L R T i j (r.idxOf i) (s.idxOf j) (by
    intro e he
    obtain ⟨⟨h1,h2⟩,h3,h4⟩ := H.bounds e he
    exact ⟨idxR h1 i,idxR h2 i,idxT h3 j,idxT h4 j⟩)
  have getR {i} (hi : i < w.length) : d (R i) = w.getD i 0 := by
    rw [← er,List.getD_eq_getElem (List.map d r) 0
      (by simpa using (show i < r.length by omega)),List.getElem_map]
    unfold R
    rw [List.getD_eq_getElem r x (by omega)]
  refine ⟨M,R u,R v,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    rw [vol,mass r d nr,er]
    change vx (L.map (draw R T)) i + _ + _ = _
    rw [(sums i Y).1,← (H.row (r.idxOf i)).1]
    simp only [h,idxR hL.1,idxR hR.1]
  · intro j
    exact congrArg (fun z => z + h (T A) j + h (T B) j) (sums x j).2.1
  · intro i j
    change Even (xy (L.map (draw R T)) i j)
    rw [(sums i j).2.2]
    exact even_load (H.row _).2.1 _
  · intro i j hij
    obtain ⟨hi,hj⟩ := hitBounds H.bounds (back hij)
    have hj' : j ∈ s := List.idxOf_lt_length_iff.mp (by omega)
    have hv : vol t s0 j = t j := by
      rw [finfo,ef,List.getD_eq_getElem (List.map (tag (d x) Y t) s) 0
        (by simpa using List.idxOf_lt_length_of_mem hj'),
        List.getElem_map,List.getElem_idxOf (List.idxOf_lt_length_of_mem hj')]
      have := ht j
      unfold tag decode
      split_ifs <;> omega
    have he := fee j
    have := (ht j).1
    refine ⟨List.idxOf_lt_length_iff.mp (by omega),?_⟩
    unfold U at he ⊢
    omega
  · intro g hg i
    obtain ⟨z,hz⟩ := mono_fibre (H.row (r.idxOf i)).2.2 (fun j => g i (T j)) (by
      intro p hp
      obtain ⟨e,he,hi,rfl⟩ := fibre_mem.mp hp
      have hh := hg (draw R T e) (List.mem_map.mpr ⟨e,he,rfl⟩)
      have bd := H.bounds e he
      rcases atEnd_iff.mp hi with hi | hi
      · rw [← (idxR bd.1.1 i).mpr hi]
        exact hh.1
      rw [← (idxR bd.1.2 i).mpr hi]
      exact hh.2)
    refine ⟨z,fun j hj => ?_⟩
    have hc := back hj
    have eq := (idxT (hitBounds H.bounds hc).2 j).mpr rfl
    simpa only [eq] using hz _ hc
  · intro g hg j
    obtain ⟨z,hz⟩ := mono_fibre (H.col (s.idxOf j)).2 (fun i => g (R i) j) (by
      intro p hp
      obtain ⟨e,he,hj,rfl⟩ := fibre_mem.mp hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he
      have hh := hg (draw R T q) (List.mem_map.mpr ⟨q,hq,rfl⟩)
      have bd := H.bounds q hq
      rcases atEnd_iff.mp hj with hj | hj
      · rw [← (idxT bd.2.1 j).mpr hj]
        exact hh.1
      rw [← (idxT bd.2.2 j).mpr hj]
      exact hh.2)
    refine ⟨z,fun i hi => ?_⟩
    have hc := back hi
    have eq := (idxR (hitBounds H.bounds hc).1 i).mpr rfl
    simpa only [eq] using hz _ (transpose_meets.mpr hc)
  · intro α β hab
    have hh := H.chain (fun i => α (R i)) (by
      intro e he
      have hm : draw R T e ∈ M := List.mem_map.mpr ⟨e,he,rfl⟩
      exact (hab _ _ (.inl ⟨_,hm,.inl rfl,.inl rfl⟩)).trans
        (hab _ _ (.inl ⟨_,hm,.inr rfl,.inl rfl⟩)).symm)
    refine ⟨α (R 0),fun i j hij => ?_⟩
    have hi := (hitBounds H.bounds (back hij)).1
    have he := (idxR hi i).mpr rfl
    simpa only [he] using hh _ hi
  · intro hy
    have hi := List.idxOf_lt_length_of_mem (ps.mem_iff.mpr hy)
    have hj : s.idxOf Y < f.length := by omega
    obtain ⟨i,h1,h2,h3⟩ := H.mark _ hj
    have eq := (idxT hj Y).mpr rfl
    refine ⟨R i,?_,.inl (by simpa only [eq] using forward h3)⟩
    rw [getR h1,h2,ef,List.getD_eq_getElem (List.map (tag (d x) Y t) s) 0
      (by simpa using hi),List.getElem_map,List.getElem_idxOf hi]
    have := ht Y
    unfold want tag
    split_ifs <;> omega

private def UnitBlock (a b g : ℕ) (F : Multiset ℕ) :=
  ∃ k, k + 1 = F.card + g ∧ Slab a b k F

private def Works (a b g : ℕ) (F : Multiset ℕ) : Prop :=
  ∀ (n m : ℕ) (d : Fin n → ℕ) (x : Fin n) (Y : Fin m) (t : Fin m → ℕ),
    (d x = 2 ∨ d x = 3) → (d x = 3 → t Y ≤ 5) → (∀ j, 0 < t j ∧ t j ≤ 10) →
    ∀ s : List (Fin m), s.Nodup → (s.map (tag (d x) Y t) : Multiset ℕ) = F →
      Done d (d x) Y a b (F.card + g) (vol t s) (Y ∈ s) (fun _ => False)

section
variable {a b g a' b' g' : ℕ} {F G : Multiset ℕ}

private theorem startBlock (piece : UnitBlock a b g F) : Works a b g F := by
  obtain ⟨k,hk,piece⟩ := piece
  intro n m d x Y t dx small ht s ns es
  obtain ⟨A,B,u,hb,fee⟩ := piece d x Y t dx ht s ns es
  have stop : Path d (d x) Y B B 0 0 0 (fun _ => 0) False (fun _ => False) :=
    ⟨[],by simp [Bill],.stop rfl (fun _ => rfl) id (fun _ h0 => h0.elim)⟩
  refine ⟨A,B,k,u,fun _ => False,hk,?_,fee,fun _ => id⟩
  exact pre hb stop (by intro j _ hj; simp at hj; exact hj.symm)
    (fun _ => rfl) Or.inl (fun _ h0 => h0.elim)

private theorem splitFaces {s : List (Fin m)} {p : Fin m → ℕ}
    (es : (s.map p : Multiset ℕ) = F + G) :
    ∃ l r, List.Perm (l ++ r) s ∧ (l.map p : Multiset ℕ) = F ∧ (r.map p : Multiset ℕ) = G := by
  have eq : (s.map p : Multiset ℕ) = (F.toList ++ G.toList : List ℕ) := by
    rw [← Multiset.coe_add,Multiset.coe_toList,Multiset.coe_toList,es]
  obtain ⟨z,ez,hz⟩ := arrange eq
  obtain ⟨l,r,rfl,el,er⟩ := splitList ez.symm
  exact ⟨l,r,hz,by rw [el,Multiset.coe_toList],by rw [er,Multiset.coe_toList]⟩

private theorem away {t : Fin m → ℕ} {l : List (Fin m)} {j}
    (hj : 0 < vol t l j) : j ∈ l := by
  by_contra hn
  have he : vol t l j = 0 := by
    clear hj
    induction l with
    | nil => rfl
    | cons v l ih =>
      simp only [List.mem_cons,not_or] at hn
      have := ih hn.2
      simp only [vol,List.map_cons,List.sum_cons,h,if_neg (Ne.symm hn.1),mul_zero,zero_add]
      exact this
  omega

private theorem glue (piece : UnitBlock a b g F) (old : Works a' b' g' G) :
    Works (a+a') (b+b') (g+g') (F+G) := by
  intro n m d x Y t dx small ht s ns es
  obtain ⟨l,r,ps,el,er⟩ := splitFaces es
  have nd := ps.nodup_iff.mpr ns
  rw [List.nodup_append'] at nd
  obtain ⟨k,hk,piece⟩ := piece
  obtain ⟨A,B,u,bit,fee⟩ := piece d x Y t dx ht l nd.1 el
  obtain ⟨C,Z,q,f,R,hq,path,eq,_⟩ := old n m d x Y t dx small ht r nd.2.1 er
  have dis (j) (hj : 0 < u j) : vol t r j = 0 := by
    have h1 := fee j
    by_contra hn
    exact nd.2.2 (away (t := t) (l := l) (j := j) (by omega)) (away (Nat.pos_of_ne_zero hn))
  let z := fun j => pay B C 3 3 j + f j
  have bridge : Path d (d x) Y B Z (0+a') (0+b') (1+q) z (Y ∈ r) R := by
    refine pre (brbase d (d x) Y B C) path ?_ (fun _ => rfl) Or.inr (fun _ => Or.inr)
    intro j hu hj
    by_cases he : C = j
    · exact he.symm
    have hb : B = j := by by_contra hn; simp [pay,h,he,hn] at hu
    have hh := dis j (bit.1 j (.inr hb))
    have heq := eq j
    unfold h at heq
    split_ifs at heq <;> grind
  rw [Nat.zero_add,Nat.zero_add] at bridge
  refine ⟨A,Z,k+(1+q),fun j => u j + z j,R,?_,?_,?_,fun _ hh => hh.elim⟩
  · rw [Multiset.card_add]
    omega
  · refine pre bit bridge ?_ (fun _ => rfl) (fun hy => List.mem_append.mp (ps.mem_iff.mpr hy))
      (fun _ => Or.inr)
    intro j hu hj
    by_contra hn
    have hh := dis j hu
    have heq := eq j
    simp only [z,pay,h,if_neg (Ne.symm hn)] at hj heq
    split_ifs at hj heq <;> grind
  · intro j
    have hv : vol t s j = vol t l j + vol t r j := by
      rw [← show vol t (l ++ r) j = vol t s j from (ps.map (fun v => t v * h v j)).sum_eq]
      simp [vol]
    rw [hv,fee j,eq j]
    dsimp only [z,pay]
    omega

private theorem six (old : Works a b g F) : Works a b g ({6} + F) := by
  intro n m d x Y t dx small ht s ns es
  obtain ⟨l,r,ps,el,er⟩ := splitFaces es
  have nd := ps.nodup_iff.mpr ns
  rw [List.nodup_append'] at nd
  have he : l.map (tag (d x) Y t) = [6] := by
    apply List.perm_singleton.mp
    exact Multiset.coe_eq_coe.mp el
  rcases l with _ | ⟨A,l⟩
  · simp at he
  simp only [List.map_cons,List.cons.injEq,List.map_eq_nil_iff] at he
  obtain ⟨ha,rfl⟩ := he
  have htA := ht A
  unfold tag at ha
  split at ha
  · omega
  rename_i hn
  obtain ⟨B,Z,q,f,R,hq,path,eq,_⟩ := old n m d x Y t dx small ht r nd.2.1 er
  by_cases yy : Y = A
  · subst A
    -- A six cannot be the cubic mark in the application below.
    exfalso
    rcases dx with hd | hd
    · exact hn ⟨hd,rfl⟩
    have := small hd
    omega
  have hzero : vol t r A = 0 := by
    by_contra hh
    exact nd.2.2 List.mem_cons_self (away (Nat.pos_of_ne_zero hh))
  refine ⟨A,Z,1+q,fun j => pay A B 3 3 j + f j,R,?_,?_,?_,fun _ hh => hh.elim⟩
  · rw [Multiset.card_add,Multiset.card_singleton]
    omega
  · rw [← Nat.zero_add a,← Nat.zero_add b]
    refine pre (brbase d (d x) Y A B) path ?_ (fun _ => rfl) ?_ (fun _ => Or.inr)
    · intro j hj hj'
      by_cases hb : B = j
      · exact hb.symm
      have heq : A = j := by by_contra h0; simp [pay,h,h0,hb] at hj
      subst j
      have := eq A
      unfold h at this
      split_ifs at this <;> grind
    · intro hy
      have := ps.mem_iff.mpr hy
      exact .inr (by simpa [yy] using this)
  · intro j
    have hv : vol t s j = vol t ([A] ++ r) j := (ps.symm.map (fun v => t v * h v j)).sum_eq
    rw [hv,show vol t ([A] ++ r) j = t A * h A j + vol t r j by simp [vol],eq j,ha]
    dsimp only [pay]
    omega
end

/- Inventory of ordinary faces followed by the possible marked face.
The tag p is zero or 10 plus the marked degree. -/
private def bag (i j k l r s v : ℕ) : Multiset ℕ :=
  Multiset.replicate i 1 + Multiset.replicate j 2 + Multiset.replicate k 3 +
  Multiset.replicate l 4 + Multiset.replicate r 5 + Multiset.replicate s 6 +
  Multiset.replicate v 7

private def charge (a b g i j k l r p : ℕ) :=
  4*a + 2*b + 6*g + 5*i + 4*j + 3*k + 2*l + r + (if p = 0 then 0 else 18-p)

private def stock (a b g i j k l r s p : ℕ) :=
  bag i j k l r s (charge a b g i j k l r p) +
    (if p = 0 then 0 else ({p} : Multiset ℕ))

private def Plan (a b g i j k l r s p : ℕ) :=
  Works a (b + (if p = 0 then 0 else 1)) g (stock a b g i j k l r s p)

private theorem checkedBlock {w f : List ℕ} {a b g k : ℕ} {F : Multiset ℕ}
    (L : List EdgeN) (u A v B : ℕ)
    (test : check L w f u A v B = true) (bill : Bill w a b k)
    (cost : k+1 = f.length+g) (eq : (f : Multiset ℕ) = F) : UnitBlock a b g F := by
  subst F
  exact ⟨k,cost,certify test bill⟩

/- The following are the side matchings of the traces after removal of
the initial pair of triangles. Rows are ordered by distance from the input.
Each computation is a closed Boolean equality checked by the kernel. -/

private theorem block2 : UnitBlock 0 0 0 (stock 0 0 0 0 1 0 0 0 0 0) := by
  refine checkedBlock (w := [3,3,3,3,3,3,3,3]) (f := [7,7,7,2,7]) (k := 4)
    [((0,1),0,1),((1,2),0,2),((0,2),0,1),((2,4),1,2),((4,7),1,3),((4,7),2,3),
      ((7,5),1,2),((5,3),1,4),((1,3),1,2),((3,6),2,4),((5,6),2,4)] 0 0 6 4 ?_ ?_ rfl ?_
  · decide +kernel
  · unfold Bill
    decide +kernel
  · change (([7,7,7,2,7] : List ℕ) : Multiset ℕ) = ([2,7,7,7,7] : List ℕ)
    exact Multiset.coe_eq_coe.mpr (by decide +kernel)

private theorem block4 : UnitBlock 0 0 0 (stock 0 0 0 0 0 0 1 0 0 0) := by
  refine checkedBlock (w := [3,3,3,3]) (f := [7,4,7]) (k := 2)
    [((0,1),0,1),((1,2),0,2),((0,2),0,1),((2,3),1,2),((1,3),1,2)] 0 0 3 2 ?_ ?_ rfl ?_
  · decide +kernel
  · unfold Bill
    decide +kernel
  · change (([7,4,7] : List ℕ) : Multiset ℕ) = ([4,7,7] : List ℕ)
    exact Multiset.coe_eq_coe.mpr (by decide +kernel)

private theorem blockm2 : UnitBlock 0 1 0 (stock 0 1 0 0 0 0 0 0 0 0) := by
  refine checkedBlock (w := [3,2,3]) (f := [7,7]) (k := 1)
    [((0,1),0,1),((1,2),0,1),((0,2),0,1)] 0 0 2 1 ?_ ?_ rfl ?_
  · decide +kernel
  · unfold Bill
    decide +kernel
  · change (([7,7] : List ℕ) : Multiset ℕ) = ([7,7] : List ℕ)
    exact Multiset.coe_eq_coe.mpr (by decide +kernel)

private theorem blockm4 : UnitBlock 1 0 0 (stock 1 0 0 0 0 0 0 0 0 0) := by
  refine checkedBlock (w := [3,3,3,3,3,3,3,1]) (f := [7,7,7,7]) (k := 3)
    [((0,1),0,1),((1,2),0,2),((0,2),0,1),((2,4),1,2),((4,7),2,2),((4,5),1,2),
      ((1,3),2,1),((5,3),2,3),((5,6),1,3),((3,6),1,3)] 0 0 6 3 ?_ ?_ rfl ?_
  · decide +kernel
  · unfold Bill
    decide +kernel
  · change (([7,7,7,7] : List ℕ) : Multiset ℕ) = ([7,7,7,7] : List ℕ)
    exact Multiset.coe_eq_coe.mpr (by decide +kernel)

private theorem block1_1 : UnitBlock 0 0 0 (stock 0 0 0 2 0 0 0 0 0 0) := by
  refine checkedBlock (w := [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (f := [7,7,7,7,1,7,7,7,7,7,7,1]) (k := 11)
    [((0,1),0,1),((1,2),0,2),((0,2),0,1),((2,4),1,2),((4,7),1,3),((7,11),3,3),
      ((11,11),3,4),((7,5),1,3),((5,3),1,5),((1,3),1,2),((4,8),3,2),((5,8),3,5),
      ((8,9),5,2),((3,6),2,5),((9,6),2,6),((6,10),6,5),((9,12),5,6),((10,12),5,7),
      ((12,14),7,6),((14,17),7,8),((17,19),7,9),((17,18),9,8),((18,21),8,8),((21,21),8,11),
      ((14,15),8,6),((18,15),8,9),((10,13),6,7),((15,13),6,9),((19,16),7,10),((13,16),7,9),
      ((16,20),9,10),((19,20),9,10)] 0 0 20 10 ?_ ?_ rfl ?_
  · decide +kernel
  · unfold Bill
    decide +kernel
  · change (([7,7,7,7,1,7,7,7,7,7,7,1] : List ℕ) : Multiset ℕ) = ([1,1,7,7,7,7,7,7,7,7,7,7] : List ℕ)
    exact Multiset.coe_eq_coe.mpr (by decide +kernel)

private theorem block3_3 : UnitBlock 0 0 0 (stock 0 0 0 0 0 2 0 0 0 0) := by
  refine checkedBlock (w := [3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (f := [7,7,7,3,7,3,7,7]) (k := 7)
    [((0,1),0,1),((1,2),0,2),((0,2),0,1),((2,4),1,2),((4,7),1,3),((4,8),3,2),
      ((7,8),3,4),((8,9),4,2),((9,10),4,5),((9,5),5,2),((10,5),5,6),((1,3),2,1),
      ((5,3),2,6),((7,6),1,4),((3,6),1,6),((6,11),6,4),((10,12),4,6),((11,12),4,7),
      ((11,13),6,7),((12,13),6,7)] 0 0 13 7 ?_ ?_ rfl ?_
  · decide +kernel
  · unfold Bill
    decide +kernel
  · change (([7,7,7,3,7,3,7,7] : List ℕ) : Multiset ℕ) = ([3,3,7,7,7,7,7,7] : List ℕ)
    exact Multiset.coe_eq_coe.mpr (by decide +kernel)

private theorem block5_5 : UnitBlock 0 0 0 (stock 0 0 0 0 0 0 0 2 0 0) := by
  refine checkedBlock (w := [3,3,3,3,3,3]) (f := [7,5,5,7]) (k := 3)
    [((0,1),0,1),((1,2),0,2),((0,2),0,1),((2,4),1,2),((4,3),1,3),((1,3),1,2),
      ((3,5),2,3),((4,5),2,3)] 0 0 5 3 ?_ ?_ rfl ?_
  · decide +kernel
  · unfold Bill
    decide +kernel
  · change (([7,5,5,7] : List ℕ) : Multiset ℕ) = ([5,5,7,7] : List ℕ)
    exact Multiset.coe_eq_coe.mpr (by decide +kernel)

private theorem block13 : UnitBlock 0 1 0 (stock 0 0 0 0 0 0 0 0 0 13) := by
  refine checkedBlock (w := [3,3,3,3,3,3,3,3,3,2,3]) (f := [7,7,7,7,13,7]) (k := 5)
    [((0,1),0,1),((1,2),0,2),((0,2),0,1),((2,4),1,2),((4,7),1,3),((7,9),4,3),
      ((9,5),4,3),((7,5),4,1),((5,3),1,3),((1,3),1,2),((3,6),2,3),((4,8),3,2),
      ((6,8),3,5),((6,10),2,5),((8,10),2,5)] 0 0 10 5 ?_ ?_ rfl ?_
  · decide +kernel
  · unfold Bill
    decide +kernel
  · change (([7,7,7,7,13,7] : List ℕ) : Multiset ℕ) = ([7,7,7,7,7,13] : List ℕ)
    exact Multiset.coe_eq_coe.mpr (by decide +kernel)

private theorem block15 : UnitBlock 0 1 0 (stock 0 0 0 0 0 0 0 0 0 15) := by
  refine checkedBlock (w := [3,3,3,2,3,3,3]) (f := [7,7,15,7]) (k := 3)
    [((0,1),0,1),((1,3),2,1),((1,2),0,2),((0,2),0,1),((2,4),1,2),((3,5),2,1),
      ((4,5),2,3),((4,6),1,3),((5,6),1,3)] 0 0 6 3 ?_ ?_ rfl ?_
  · decide +kernel
  · unfold Bill
    decide +kernel
  · change (([7,7,15,7] : List ℕ) : Multiset ℕ) = ([7,7,7,15] : List ℕ)
    exact Multiset.coe_eq_coe.mpr (by decide +kernel)

private theorem block17 : UnitBlock 0 1 0 (stock 0 0 0 0 0 0 0 0 0 17) := by
  refine checkedBlock (w := [3,2,3]) (f := [7,17]) (k := 1)
    [((0,1),1,0),((0,2),0,1),((1,2),0,1)] 0 0 2 1 ?_ ?_ rfl ?_
  · decide +kernel
  · unfold Bill
    decide +kernel
  · change (([7,17] : List ℕ) : Multiset ℕ) = ([7,17] : List ℕ)
    exact Multiset.coe_eq_coe.mpr (by decide +kernel)

private theorem block0_1 : UnitBlock 0 0 1 (stock 0 0 1 1 0 0 0 0 0 0) := by
  refine checkedBlock (w := [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (f := [7,7,7,7,7,7,1,7,7,7,7,7]) (k := 12)
    [((0,1),0,1),((1,2),0,2),((0,2),0,1),((2,4),1,2),((4,7),1,3),((7,5),1,4),
      ((5,3),1,5),((1,3),1,2),((3,6),2,5),((6,10),5,5),((10,10),5,6),((5,9),5,4),
      ((6,9),5,2),((9,8),2,4),((4,8),2,3),((8,12),3,4),((12,15),3,7),((15,13),3,8),
      ((13,11),3,9),((7,11),3,4),((11,14),4,9),((12,14),4,7),((14,17),7,9),((17,21),7,10),
      ((21,23),10,10),((21,23),7,10),((23,18),7,10),((15,18),7,8),((17,22),10,9),((18,22),10,8),
      ((22,19),8,9),((13,16),9,8),((19,16),9,11),((19,20),8,11),((16,20),8,11)] 0 0 20 11 ?_ ?_ rfl ?_
  · decide +kernel
  · unfold Bill
    decide +kernel
  · change (([7,7,7,7,7,7,1,7,7,7,7,7] : List ℕ) : Multiset ℕ) = ([1,7,7,7,7,7,7,7,7,7,7,7] : List ℕ)
    exact Multiset.coe_eq_coe.mpr (by decide +kernel)

private theorem block0_3 : UnitBlock 0 0 1 (stock 0 0 1 0 0 1 0 0 0 0) := by
  refine checkedBlock (w := [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (f := [7,7,7,3,7,7,7,7,7,7]) (k := 10)
    [((0,1),0,1),((1,2),0,2),((0,2),0,1),((2,4),1,2),((4,7),1,3),((4,8),3,2),
      ((7,8),3,4),((8,9),4,2),((9,12),4,5),((12,15),4,6),((12,17),6,5),((17,18),6,6),
      ((17,18),6,5),((18,13),6,5),((15,13),6,7),((13,10),7,5),((9,5),5,2),((10,5),5,8),
      ((1,3),2,1),((5,3),2,8),((7,6),1,4),((3,6),1,8),((15,11),4,7),((6,11),4,8),
      ((11,16),8,7),((16,14),8,9),((10,14),8,7),((14,19),7,9),((16,19),7,9)] 0 0 19 9 ?_ ?_ rfl ?_
  · decide +kernel
  · unfold Bill
    decide +kernel
  · change (([7,7,7,3,7,7,7,7,7,7] : List ℕ) : Multiset ℕ) = ([3,7,7,7,7,7,7,7,7,7] : List ℕ)
    exact Multiset.coe_eq_coe.mpr (by decide +kernel)

private theorem block0_1_3 : UnitBlock 0 0 1 (stock 0 0 1 1 0 1 0 0 0 0) := by
  refine checkedBlock (w := [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (f := [7,7,7,3,7,7,7,7,1,7,7,7,7,7,7,7]) (k := 16)
    [((0,1),0,1),((1,2),0,2),((0,2),0,1),((2,4),1,2),((4,7),1,3),((4,8),3,2),
      ((7,8),3,4),((8,10),4,2),((10,14),4,5),((14,12),4,6),((14,19),6,5),((19,23),6,6),
      ((23,23),6,8),((19,17),6,5),((12,17),6,7),((12,9),4,7),((9,5),4,9),((7,5),4,1),
      ((5,3),1,9),((1,3),1,2),((3,6),2,9),((10,6),2,5),((6,11),5,9),((11,15),5,10),
      ((17,15),5,7),((15,20),7,10),((20,18),7,11),((18,13),7,12),((9,13),7,9),((13,16),9,12),
      ((11,16),9,10),((16,21),10,12),((21,25),10,13),((25,24),10,14),((20,24),10,11),((24,29),11,14),
      ((29,31),14,14),((29,31),11,14),((25,27),14,13),((31,27),14,11),((27,22),11,13),((18,22),11,12),
      ((22,28),12,13),((28,26),12,15),((21,26),12,13),((26,30),13,15),((28,30),13,15)] 0 0 30 15 ?_ ?_ rfl ?_
  · decide +kernel
  · unfold Bill
    decide +kernel
  · change (([7,7,7,3,7,7,7,7,1,7,7,7,7,7,7,7] : List ℕ) : Multiset ℕ) = ([1,3,7,7,7,7,7,7,7,7,7,7,7,7,7,7] : List ℕ)
    exact Multiset.coe_eq_coe.mpr (by decide +kernel)

private theorem block0_5 : UnitBlock 0 0 1 (stock 0 0 1 0 0 0 0 1 0 0) := by
  refine checkedBlock (w := [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (f := [7,7,5,7,7,7,7,7]) (k := 8)
    [((0,1),0,1),((1,2),0,2),((0,2),0,1),((2,4),1,2),((4,7),1,3),((7,5),1,4),
      ((5,3),1,5),((1,3),1,2),((3,6),2,5),((4,6),2,3),((6,9),3,5),((9,13),3,6),
      ((13,15),6,6),((13,15),3,6),((15,10),3,6),((7,10),3,4),((9,14),6,5),((10,14),6,4),
      ((14,11),4,5),((5,8),5,4),((11,8),5,7),((11,12),4,7),((8,12),4,7)] 0 0 12 7 ?_ ?_ rfl ?_
  · decide +kernel
  · unfold Bill
    decide +kernel
  · change (([7,7,5,7,7,7,7,7] : List ℕ) : Multiset ℕ) = ([5,7,7,7,7,7,7,7] : List ℕ)
    exact Multiset.coe_eq_coe.mpr (by decide +kernel)

private theorem block0_1_5 : UnitBlock 0 0 1 (stock 0 0 1 1 0 0 0 1 0 0) := by
  refine checkedBlock (w := [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (f := [7,5,7,7,7,7,7,7,7,7,7,1,7,7]) (k := 14)
    [((0,1),0,1),((1,2),0,2),((0,2),0,1),((2,4),1,2),((4,3),1,3),((1,3),1,2),
      ((3,5),2,3),((5,7),2,4),((7,6),2,5),((4,6),2,3),((6,9),3,5),((9,11),3,6),
      ((11,8),3,7),((5,8),3,4),((8,12),4,7),((12,17),4,8),((17,14),8,8),((17,14),4,8),
      ((14,10),4,8),((7,10),4,5),((12,15),8,7),((10,15),8,5),((15,18),5,7),((18,13),5,9),
      ((9,13),5,6),((13,19),6,9),((19,22),6,10),((22,25),10,10),((25,25),10,11),((22,20),6,10),
      ((20,16),6,12),((11,16),6,7),((16,21),7,12),((18,21),7,9),((19,23),10,9),((20,23),10,12),
      ((23,26),12,9),((21,24),9,12),((26,24),9,13),((26,27),12,13),((24,27),12,13)] 0 0 27 13 ?_ ?_ rfl ?_
  · decide +kernel
  · unfold Bill
    decide +kernel
  · change (([7,5,7,7,7,7,7,7,7,7,7,1,7,7] : List ℕ) : Multiset ℕ) = ([1,5,7,7,7,7,7,7,7,7,7,7,7,7] : List ℕ)
    exact Multiset.coe_eq_coe.mpr (by decide +kernel)

private theorem block0_3_5 : UnitBlock 0 0 1 (stock 0 0 1 0 0 1 0 1 0 0) := by
  refine checkedBlock (w := [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (f := [7,5,7,7,7,7,7,7,7,7,7,3]) (k := 12)
    [((0,1),0,1),((1,2),0,2),((0,2),0,1),((2,4),1,2),((4,3),1,3),((1,3),1,2),
      ((3,5),2,3),((5,7),2,4),((7,6),2,5),((4,6),2,3),((6,9),3,5),((9,11),3,6),
      ((11,8),3,7),((5,8),3,4),((8,12),4,7),((12,17),4,8),((17,14),8,8),((17,14),4,8),
      ((14,10),4,8),((7,10),4,5),((12,15),8,7),((10,15),8,5),((15,18),5,7),((18,13),5,9),
      ((9,13),5,6),((13,19),6,9),((11,16),7,6),((16,20),7,11),((18,20),7,9),((16,21),11,6),
      ((20,21),11,9),((19,22),6,10),((21,22),6,9),((22,23),9,10),((19,23),9,10)] 0 0 23 10 ?_ ?_ rfl ?_
  · decide +kernel
  · unfold Bill
    decide +kernel
  · change (([7,5,7,7,7,7,7,7,7,7,7,3] : List ℕ) : Multiset ℕ) = ([3,5,7,7,7,7,7,7,7,7,7,7] : List ℕ)
    exact Multiset.coe_eq_coe.mpr (by decide +kernel)

private theorem block0_1_3_5 : UnitBlock 0 0 1 (stock 0 0 1 1 0 1 0 1 0 0) := by
  refine checkedBlock (w := [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (f := [7,5,7,7,3,7,7,7,7,7,7,7,7,7,7,7,7,1]) (k := 18)
    [((0,1),0,1),((1,2),0,2),((0,2),0,1),((2,4),1,2),((4,3),1,3),((1,3),1,2),
      ((3,5),2,3),((5,7),2,4),((7,6),2,5),((4,6),2,3),((5,8),4,3),((7,8),4,5),
      ((8,10),5,3),((6,9),3,5),((10,9),3,6),((9,11),6,5),((10,12),5,6),((11,12),5,7),
      ((12,14),7,6),((14,17),7,8),((17,18),7,9),((18,15),7,10),((15,13),7,11),((11,13),7,6),
      ((13,16),6,11),((14,16),6,8),((16,20),8,11),((20,25),8,12),((25,27),12,12),((25,27),8,12),
      ((27,21),8,12),((17,21),8,9),((20,26),12,11),((21,26),12,9),((26,23),9,11),((15,19),11,10),
      ((23,19),11,13),((19,24),13,10),((24,30),13,14),((30,33),13,15),((24,31),14,10),((31,34),14,14),
      ((34,34),14,17),((31,28),14,10),((30,28),14,15),((18,22),10,9),((28,22),10,15),((23,29),9,13),
      ((22,29),9,15),((33,32),13,16),((29,32),13,15),((32,35),15,16),((33,35),15,16)] 0 0 35 16 ?_ ?_ rfl ?_
  · decide +kernel
  · unfold Bill
    decide +kernel
  · change (([7,5,7,7,3,7,7,7,7,7,7,7,7,7,7,7,7,1] : List ℕ) : Multiset ℕ) = ([1,3,5,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7] : List ℕ)
    exact Multiset.coe_eq_coe.mpr (by decide +kernel)

private theorem block14_0 : UnitBlock 0 1 1 (stock 0 0 1 0 0 0 0 0 0 14) := by
  refine checkedBlock (w := [3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (f := [7,7,7,14,7,7,7,7,7,7,7]) (k := 11)
    [((0,1),0,1),((1,2),0,2),((0,2),0,1),((2,4),1,2),((4,7),3,2),((4,8),1,3),
      ((7,9),3,2),((8,9),3,4),((9,5),4,2),((1,3),2,1),((5,3),2,5),((8,6),1,4),
      ((3,6),1,5),((6,11),5,4),((11,14),5,6),((14,12),5,7),((12,10),5,8),((5,10),5,4),
      ((10,13),4,8),((11,13),4,6),((13,16),6,8),((16,20),6,9),((20,22),9,9),((20,22),6,9),
      ((22,17),6,9),((14,17),6,7),((16,21),9,8),((17,21),9,7),((21,18),7,8),((12,15),8,7),
      ((18,15),8,10),((18,19),7,10),((15,19),7,10)] 0 0 19 10 ?_ ?_ rfl ?_
  · decide +kernel
  · unfold Bill
    decide +kernel
  · change (([7,7,7,14,7,7,7,7,7,7,7] : List ℕ) : Multiset ℕ) = ([7,7,7,7,7,7,7,7,7,7,14] : List ℕ)
    exact Multiset.coe_eq_coe.mpr (by decide +kernel)

private theorem block14_0_1 : UnitBlock 0 1 1 (stock 0 0 1 1 0 0 0 0 0 14) := by
  refine checkedBlock (w := [3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (f := [7,7,7,14,7,7,7,7,7,7,7,1,7,7,7,7,7]) (k := 17)
    [((0,1),0,1),((1,2),0,2),((0,2),0,1),((2,4),1,2),((4,7),3,2),((4,8),1,3),
      ((7,9),3,2),((8,9),3,4),((9,5),4,2),((1,3),2,1),((5,3),2,5),((8,6),1,4),
      ((3,6),1,5),((6,11),5,4),((11,14),5,6),((14,12),5,7),((12,10),5,8),((5,10),5,4),
      ((10,13),4,8),((11,13),4,6),((13,16),6,8),((16,20),6,9),((20,22),6,10),((22,28),10,10),
      ((28,28),10,11),((22,17),6,10),((14,17),6,7),((20,23),10,9),((17,23),10,7),((23,24),7,9),
      ((24,18),7,12),((18,15),7,13),((12,15),7,8),((15,19),8,13),((19,21),8,14),((16,21),8,9),
      ((21,27),9,14),((27,29),9,15),((24,29),9,12),((29,33),12,15),((33,34),15,15),((33,34),12,15),
      ((27,30),15,14),((34,30),15,12),((30,25),12,14),((18,25),12,13),((25,31),13,14),((19,26),14,13),
      ((31,26),14,16),((31,32),13,16),((26,32),13,16)] 0 0 32 16 ?_ ?_ rfl ?_
  · decide +kernel
  · unfold Bill
    decide +kernel
  · change (([7,7,7,14,7,7,7,7,7,7,7,1,7,7,7,7,7] : List ℕ) : Multiset ℕ) = ([1,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,14] : List ℕ)
    exact Multiset.coe_eq_coe.mpr (by decide +kernel)

private theorem block14_0_3 : UnitBlock 0 1 1 (stock 0 0 1 0 0 1 0 0 0 14) := by
  refine checkedBlock (w := [3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (f := [7,7,7,14,7,7,7,7,7,7,7,3,7,7,7]) (k := 15)
    [((0,1),0,1),((1,2),0,2),((0,2),0,1),((2,4),1,2),((4,7),3,2),((4,8),1,3),
      ((7,9),3,2),((8,9),3,4),((9,5),4,2),((1,3),2,1),((5,3),2,5),((8,6),1,4),
      ((3,6),1,5),((6,11),5,4),((11,14),5,6),((14,12),5,7),((12,10),5,8),((5,10),5,4),
      ((10,13),4,8),((11,13),4,6),((13,16),6,8),((16,20),6,9),((20,22),6,10),((22,17),6,11),
      ((14,17),6,7),((22,23),11,10),((17,23),11,7),((23,24),7,10),((24,18),7,12),((18,15),7,13),
      ((12,15),7,8),((20,27),10,9),((18,25),13,12),((25,26),13,13),((25,26),13,12),((26,19),13,12),
      ((15,19),13,8),((19,21),8,12),((16,21),8,9),((24,28),12,10),((21,28),12,9),((27,29),10,14),
      ((28,29),10,9),((29,30),9,14),((27,30),9,14)] 0 0 30 14 ?_ ?_ rfl ?_
  · decide +kernel
  · unfold Bill
    decide +kernel
  · change (([7,7,7,14,7,7,7,7,7,7,7,3,7,7,7] : List ℕ) : Multiset ℕ) = ([3,7,7,7,7,7,7,7,7,7,7,7,7,7,14] : List ℕ)
    exact Multiset.coe_eq_coe.mpr (by decide +kernel)

private theorem block14_0_1_3 : UnitBlock 0 1 1 (stock 0 0 1 1 0 1 0 0 0 14) := by
  refine checkedBlock (w := [3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (f := [7,7,7,14,7,7,7,3,7,7,7,7,7,7,7,7,7,7,7,7,1]) (k := 21)
    [((0,1),0,1),((1,2),0,2),((0,2),0,1),((2,4),1,2),((4,7),3,2),((4,8),1,3),
      ((7,9),3,2),((8,9),3,4),((9,5),4,2),((1,3),2,1),((5,3),2,5),((8,6),1,4),
      ((3,6),1,5),((6,11),5,4),((11,14),5,6),((14,12),5,7),((12,10),5,8),((5,10),5,4),
      ((10,13),4,8),((11,13),4,6),((14,15),7,6),((12,15),7,8),((15,17),8,6),((17,18),8,9),
      ((18,16),8,10),((13,16),8,6),((16,19),6,10),((17,19),6,9),((19,21),9,10),((21,24),9,11),
      ((24,22),9,12),((22,20),9,13),((18,20),9,10),((20,23),10,13),((23,25),10,14),((21,25),10,11),
      ((25,29),11,14),((29,32),14,14),((29,32),11,14),((23,27),14,13),((32,27),14,11),((27,28),11,13),
      ((24,28),11,12),((28,30),12,13),((22,26),13,12),((30,26),13,15),((26,31),15,12),((30,33),12,15),
      ((31,33),12,16),((33,35),16,15),((35,38),16,17),((38,40),16,18),((38,39),18,17),((39,42),17,17),
      ((42,42),17,20),((35,36),17,15),((39,36),17,18),((31,34),15,16),((36,34),15,18),((40,37),16,19),
      ((34,37),16,18),((37,41),18,19),((40,41),18,19)] 0 0 41 19 ?_ ?_ rfl ?_
  · decide +kernel
  · unfold Bill
    decide +kernel
  · change (([7,7,7,14,7,7,7,3,7,7,7,7,7,7,7,7,7,7,7,7,1] : List ℕ) : Multiset ℕ) = ([1,3,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,14] : List ℕ)
    exact Multiset.coe_eq_coe.mpr (by decide +kernel)

private theorem block14_0_5 : UnitBlock 0 1 1 (stock 0 0 1 0 0 0 0 1 0 14) := by
  refine checkedBlock (w := [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3]) (f := [7,5,7,7,7,7,7,14,7,7,7,7,7]) (k := 13)
    [((0,1),0,1),((1,2),0,2),((0,2),0,1),((2,4),1,2),((4,3),1,3),((1,3),1,2),
      ((3,5),2,3),((5,7),2,4),((7,6),2,5),((4,6),2,3),((6,9),3,5),((9,11),3,6),
      ((11,16),7,6),((11,8),3,7),((5,8),3,4),((16,12),7,6),((8,12),7,4),((12,17),4,6),
      ((17,14),4,8),((14,10),4,9),((7,10),4,5),((10,15),5,9),((15,18),5,10),((18,13),5,11),
      ((9,13),5,6),((13,19),6,11),((17,19),6,8),((19,23),8,11),((15,21),10,9),((21,25),10,10),
      ((21,25),10,9),((25,22),10,9),((18,22),10,11),((14,20),9,8),((22,20),9,11),((20,24),11,8),
      ((23,24),11,12),((23,26),8,12),((24,26),8,12)] 0 0 26 12 ?_ ?_ rfl ?_
  · decide +kernel
  · unfold Bill
    decide +kernel
  · change (([7,5,7,7,7,7,7,14,7,7,7,7,7] : List ℕ) : Multiset ℕ) = ([5,7,7,7,7,7,7,7,7,7,7,7,14] : List ℕ)
    exact Multiset.coe_eq_coe.mpr (by decide +kernel)

private theorem block14_0_1_5 : UnitBlock 0 1 1 (stock 0 0 1 1 0 0 0 1 0 14) := by
  refine checkedBlock (w := [3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (f := [7,5,7,7,7,14,7,7,7,7,7,7,7,1,7,7,7,7,7]) (k := 19)
    [((0,1),0,1),((1,2),0,2),((0,2),0,1),((2,4),1,2),((4,3),1,3),((1,3),1,2),
      ((3,5),2,3),((5,7),2,4),((7,10),5,4),((7,6),2,5),((4,6),2,3),((10,9),5,4),
      ((6,9),5,3),((9,11),3,4),((11,8),3,6),((5,8),3,4),((8,12),4,6),((11,12),4,6),
      ((12,13),6,6),((13,14),6,7),((13,14),6,7),((14,15),7,7),((15,16),7,8),((16,17),7,9),
      ((15,17),7,8),((17,19),8,9),((19,22),8,10),((22,20),8,11),((20,18),8,12),((16,18),8,9),
      ((18,21),9,12),((21,25),12,12),((25,25),12,13),((20,24),12,11),((21,24),12,9),((24,23),9,11),
      ((19,23),9,10),((23,27),10,11),((27,30),10,14),((30,28),10,15),((28,26),10,16),((22,26),10,11),
      ((26,29),11,16),((27,29),11,14),((29,32),14,16),((32,36),14,17),((36,38),17,17),((36,38),14,17),
      ((38,33),14,17),((30,33),14,15),((32,37),17,16),((33,37),17,15),((37,34),15,16),((28,31),16,15),
      ((34,31),16,18),((34,35),15,18),((31,35),15,18)] 0 0 35 18 ?_ ?_ rfl ?_
  · decide +kernel
  · unfold Bill
    decide +kernel
  · change (([7,5,7,7,7,14,7,7,7,7,7,7,7,1,7,7,7,7,7] : List ℕ) : Multiset ℕ) = ([1,5,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,14] : List ℕ)
    exact Multiset.coe_eq_coe.mpr (by decide +kernel)

private theorem block14_0_3_5 : UnitBlock 0 1 1 (stock 0 0 1 0 0 1 0 1 0 14) := by
  refine checkedBlock (w := [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3]) (f := [7,5,7,7,3,7,7,7,7,7,14,7,7,7,7,7,7]) (k := 17)
    [((0,1),0,1),((1,2),0,2),((0,2),0,1),((2,4),1,2),((4,3),1,3),((1,3),1,2),
      ((3,5),2,3),((5,7),2,4),((7,6),2,5),((4,6),2,3),((5,8),4,3),((7,8),4,5),
      ((8,10),5,3),((6,9),3,5),((10,9),3,6),((9,11),6,5),((10,12),5,6),((11,12),5,7),
      ((12,14),7,6),((14,17),7,8),((17,18),7,9),((18,22),10,9),((18,15),7,10),((15,13),7,11),
      ((11,13),7,6),((13,16),6,11),((14,16),6,8),((22,19),10,9),((15,19),10,11),((19,23),11,9),
      ((23,24),11,12),((24,20),11,13),((16,20),11,8),((20,25),8,13),((25,26),8,14),((26,21),8,15),
      ((17,21),8,9),((21,27),9,15),((23,27),9,12),((27,31),12,15),((25,29),14,13),((29,33),14,14),
      ((29,33),14,13),((33,30),14,13),((26,30),14,15),((24,28),13,12),((30,28),13,15),((28,32),15,12),
      ((31,32),15,16),((31,34),12,16),((32,34),12,16)] 0 0 34 16 ?_ ?_ rfl ?_
  · decide +kernel
  · unfold Bill
    decide +kernel
  · change (([7,5,7,7,3,7,7,7,7,7,14,7,7,7,7,7,7] : List ℕ) : Multiset ℕ) = ([3,5,7,7,7,7,7,7,7,7,7,7,7,7,7,7,14] : List ℕ)
    exact Multiset.coe_eq_coe.mpr (by decide +kernel)

private theorem block14_0_1_3_5 : UnitBlock 0 1 1 (stock 0 0 1 1 0 1 0 1 0 14) := by
  refine checkedBlock (w := [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (f := [7,5,7,7,3,7,7,7,7,14,7,7,7,7,7,1,7,7,7,7,7,7,7]) (k := 23)
    [((0,1),0,1),((1,2),0,2),((0,2),0,1),((2,4),1,2),((4,3),1,3),((1,3),1,2),
      ((3,5),2,3),((5,7),2,4),((7,6),2,5),((4,6),2,3),((5,8),4,3),((7,8),4,5),
      ((8,10),5,3),((6,9),3,5),((10,9),3,6),((9,11),6,5),((10,12),5,6),((11,12),5,7),
      ((12,14),7,6),((14,17),7,8),((17,21),9,8),((17,18),7,9),((21,22),9,8),((18,22),9,10),
      ((22,25),10,8),((18,15),7,10),((15,13),7,12),((11,13),7,6),((13,16),6,12),((14,16),6,8),
      ((16,20),8,12),((25,20),8,11),((20,26),11,12),((26,30),11,13),((30,36),11,14),((36,43),14,14),
      ((43,43),14,15),((36,31),11,14),((31,27),11,16),((25,27),11,10),((30,37),14,13),((31,37),14,16),
      ((37,38),16,13),((27,23),10,16),((23,19),10,18),((15,19),10,12),((19,24),12,18),((26,24),12,13),
      ((24,29),13,18),((29,34),13,19),((38,34),13,17),((34,41),17,19),((38,32),16,17),((32,28),16,21),
      ((23,28),16,18),((28,33),18,21),((33,35),18,22),((29,35),18,19),((33,40),22,21),((40,45),22,22),
      ((40,45),22,21),((45,42),22,21),((35,42),22,19),((32,39),21,17),((42,39),21,19),((39,44),19,17),
      ((41,44),19,20),((41,46),17,20),((44,46),17,20)] 0 0 46 20 ?_ ?_ rfl ?_
  · decide +kernel
  · unfold Bill
    decide +kernel
  · change (([7,5,7,7,3,7,7,7,7,14,7,7,7,7,7,1,7,7,7,7,7,7,7] : List ℕ) : Multiset ℕ) = ([1,3,5,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,14] : List ℕ)
    exact Multiset.coe_eq_coe.mpr (by decide +kernel)

private theorem block16_0 : UnitBlock 0 1 1 (stock 0 0 1 0 0 0 0 0 0 16) := by
  refine checkedBlock (w := [3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3]) (f := [7,7,7,16,7,7,7,7,7]) (k := 9)
    [((0,1),0,1),((1,2),0,2),((0,2),0,1),((2,4),1,2),((4,7),3,2),((4,8),1,3),
      ((8,5),1,4),((5,3),1,5),((1,3),1,2),((3,6),2,5),((6,10),2,6),((7,10),2,3),
      ((10,15),3,6),((15,12),3,7),((8,12),3,4),((12,17),4,7),((17,18),7,7),((17,18),4,7),
      ((15,13),7,6),((18,13),7,4),((13,9),4,6),((5,9),4,5),((9,14),5,6),((6,11),6,5),
      ((14,11),6,8),((14,16),5,8),((11,16),5,8)] 0 0 16 8 ?_ ?_ rfl ?_
  · decide +kernel
  · unfold Bill
    decide +kernel
  · change (([7,7,7,16,7,7,7,7,7] : List ℕ) : Multiset ℕ) = ([7,7,7,7,7,7,7,7,16] : List ℕ)
    exact Multiset.coe_eq_coe.mpr (by decide +kernel)

private theorem block16_0_1 : UnitBlock 0 1 1 (stock 0 0 1 1 0 0 0 0 0 16) := by
  refine checkedBlock (w := [3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (f := [7,7,16,7,7,7,7,7,7,7,7,7,7,7,1]) (k := 15)
    [((0,1),0,1),((1,3),2,1),((1,2),0,2),((0,2),0,1),((2,4),1,2),((4,6),1,3),
      ((6,5),1,4),((3,5),1,2),((5,7),2,4),((4,7),2,3),((7,9),3,4),((9,12),3,5),
      ((12,10),3,6),((10,8),3,7),((6,8),3,4),((8,11),4,7),((11,13),4,8),((9,13),4,5),
      ((13,17),5,8),((17,20),8,8),((17,20),5,8),((11,15),8,7),((20,15),8,5),((15,16),5,7),
      ((12,16),5,6),((16,18),6,7),((10,14),7,6),((18,14),7,9),((14,19),9,6),((18,21),6,9),
      ((19,21),6,10),((21,23),10,9),((23,26),10,11),((26,28),10,12),((26,27),12,11),((27,30),11,11),
      ((30,30),11,14),((23,24),11,9),((27,24),11,12),((19,22),9,10),((24,22),9,12),((28,25),10,13),
      ((22,25),10,12),((25,29),12,13),((28,29),12,13)] 0 0 29 13 ?_ ?_ rfl ?_
  · decide +kernel
  · unfold Bill
    decide +kernel
  · change (([7,7,16,7,7,7,7,7,7,7,7,7,7,7,1] : List ℕ) : Multiset ℕ) = ([1,7,7,7,7,7,7,7,7,7,7,7,7,7,16] : List ℕ)
    exact Multiset.coe_eq_coe.mpr (by decide +kernel)

private theorem block16_0_3 : UnitBlock 0 1 1 (stock 0 0 1 0 0 1 0 0 0 16) := by
  refine checkedBlock (w := [3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (f := [7,7,16,7,7,3,7,7,7,7,7,7,7]) (k := 13)
    [((0,1),0,1),((1,3),2,1),((1,2),0,2),((0,2),0,1),((2,4),1,2),((4,6),1,3),
      ((6,5),1,4),((3,5),1,2),((5,7),2,4),((4,7),2,3),((7,9),3,4),((9,12),3,5),
      ((9,13),5,4),((12,13),5,6),((13,10),6,4),((6,8),4,3),((10,8),4,7),((12,11),3,6),
      ((8,11),3,7),((11,15),7,6),((15,18),7,8),((18,16),7,9),((16,14),7,10),((10,14),7,6),
      ((14,17),6,10),((15,17),6,8),((17,20),8,10),((20,24),8,11),((24,26),11,11),((24,26),8,11),
      ((26,21),8,11),((18,21),8,9),((20,25),11,10),((21,25),11,9),((25,22),9,10),((16,19),10,9),
      ((22,19),10,12),((22,23),9,12),((19,23),9,12)] 0 0 23 12 ?_ ?_ rfl ?_
  · decide +kernel
  · unfold Bill
    decide +kernel
  · change (([7,7,16,7,7,3,7,7,7,7,7,7,7] : List ℕ) : Multiset ℕ) = ([3,7,7,7,7,7,7,7,7,7,7,7,16] : List ℕ)
    exact Multiset.coe_eq_coe.mpr (by decide +kernel)

private theorem block16_0_1_3 : UnitBlock 0 1 1 (stock 0 0 1 1 0 1 0 0 0 16) := by
  refine checkedBlock (w := [3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (f := [7,7,16,7,7,3,7,7,7,7,7,7,7,1,7,7,7,7,7]) (k := 19)
    [((0,1),0,1),((1,3),2,1),((1,2),0,2),((0,2),0,1),((2,4),1,2),((4,6),1,3),
      ((6,5),1,4),((3,5),1,2),((5,7),2,4),((4,7),2,3),((7,9),3,4),((9,12),3,5),
      ((9,13),5,4),((12,13),5,6),((13,10),6,4),((6,8),4,3),((10,8),4,7),((12,11),3,6),
      ((8,11),3,7),((11,15),7,6),((15,18),7,8),((18,16),7,9),((16,14),7,10),((10,14),7,6),
      ((14,17),6,10),((15,17),6,8),((17,20),8,10),((20,24),8,11),((24,26),8,12),((26,32),12,12),
      ((32,32),12,13),((26,21),8,12),((18,21),8,9),((24,27),12,11),((21,27),12,9),((27,28),9,11),
      ((28,22),9,14),((22,19),9,15),((16,19),9,10),((19,23),10,15),((23,25),10,16),((20,25),10,11),
      ((25,31),11,16),((31,33),11,17),((28,33),11,14),((33,37),14,17),((37,38),17,17),((37,38),14,17),
      ((31,34),17,16),((38,34),17,14),((34,29),14,16),((22,29),14,15),((29,35),15,16),((23,30),16,15),
      ((35,30),16,18),((35,36),15,18),((30,36),15,18)] 0 0 36 18 ?_ ?_ rfl ?_
  · decide +kernel
  · unfold Bill
    decide +kernel
  · change (([7,7,16,7,7,3,7,7,7,7,7,7,7,1,7,7,7,7,7] : List ℕ) : Multiset ℕ) = ([1,3,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,16] : List ℕ)
    exact Multiset.coe_eq_coe.mpr (by decide +kernel)

private theorem block16_0_5 : UnitBlock 0 1 1 (stock 0 0 1 0 0 0 0 1 0 16) := by
  refine checkedBlock (w := [3,3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (f := [7,5,7,7,16,7,7,7,7,7,7]) (k := 11)
    [((0,1),0,1),((1,2),0,2),((0,2),0,1),((2,4),1,2),((4,3),1,3),((1,3),1,2),
      ((3,5),2,3),((5,7),4,3),((5,8),2,4),((8,6),2,5),((4,6),2,3),((6,9),3,5),
      ((9,10),3,6),((7,10),3,4),((10,13),4,6),((13,11),4,7),((8,11),4,5),((11,14),5,7),
      ((14,15),5,8),((15,12),5,9),((9,12),5,6),((12,16),6,9),((14,18),8,7),((18,22),8,8),
      ((18,22),8,7),((22,19),8,7),((15,19),8,9),((13,17),7,6),((19,17),7,9),((16,20),6,10),
      ((17,20),6,9),((20,21),9,10),((16,21),9,10)] 0 0 21 10 ?_ ?_ rfl ?_
  · decide +kernel
  · unfold Bill
    decide +kernel
  · change (([7,5,7,7,16,7,7,7,7,7,7] : List ℕ) : Multiset ℕ) = ([5,7,7,7,7,7,7,7,7,7,16] : List ℕ)
    exact Multiset.coe_eq_coe.mpr (by decide +kernel)

private theorem block16_0_1_5 : UnitBlock 0 1 1 (stock 0 0 1 1 0 0 0 1 0 16) := by
  refine checkedBlock (w := [3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (f := [7,5,7,16,7,7,7,7,7,7,7,1,7,7,7,7,7]) (k := 17)
    [((0,1),0,1),((1,2),0,2),((0,2),0,1),((2,4),1,2),((4,6),3,2),((4,3),1,3),
      ((1,3),1,2),((3,5),2,3),((5,7),2,4),((6,7),2,3),((7,8),3,4),((5,8),3,4),
      ((8,9),4,4),((9,10),4,5),((9,10),4,5),((10,11),5,5),((11,12),5,6),((12,13),5,7),
      ((11,13),5,6),((13,15),6,7),((15,18),6,8),((18,16),6,9),((16,14),6,10),((12,14),6,7),
      ((14,17),7,10),((17,21),10,10),((21,21),10,11),((16,20),10,9),((17,20),10,7),((20,19),7,9),
      ((15,19),7,8),((19,23),8,9),((23,26),8,12),((26,24),8,13),((24,22),8,14),((18,22),8,9),
      ((22,25),9,14),((23,25),9,12),((25,28),12,14),((28,32),12,15),((32,34),15,15),((32,34),12,15),
      ((34,29),12,15),((26,29),12,13),((28,33),15,14),((29,33),15,13),((33,30),13,14),((24,27),14,13),
      ((30,27),14,16),((30,31),13,16),((27,31),13,16)] 0 0 31 16 ?_ ?_ rfl ?_
  · decide +kernel
  · unfold Bill
    decide +kernel
  · change (([7,5,7,16,7,7,7,7,7,7,7,1,7,7,7,7,7] : List ℕ) : Multiset ℕ) = ([1,5,7,7,7,7,7,7,7,7,7,7,7,7,7,7,16] : List ℕ)
    exact Multiset.coe_eq_coe.mpr (by decide +kernel)

private theorem block16_0_3_5 : UnitBlock 0 1 1 (stock 0 0 1 0 0 1 0 1 0 16) := by
  refine checkedBlock (w := [3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (f := [7,5,7,16,7,7,7,7,3,7,7,7,7,7,7]) (k := 15)
    [((0,1),0,1),((1,2),0,2),((0,2),0,1),((2,4),1,2),((4,6),3,2),((4,3),1,3),
      ((1,3),1,2),((3,5),2,3),((5,7),2,4),((6,7),2,3),((7,8),3,4),((5,8),3,4),
      ((8,9),4,4),((9,10),4,5),((9,10),4,5),((10,11),5,5),((11,12),5,6),((12,13),5,7),
      ((11,13),5,6),((13,15),6,7),((15,18),6,8),((15,19),8,7),((18,19),8,9),((19,20),9,7),
      ((20,23),9,10),((23,26),9,11),((23,28),11,10),((28,29),11,11),((28,29),11,10),((29,24),11,10),
      ((26,24),11,12),((24,21),12,10),((20,16),10,7),((21,16),10,13),((12,14),7,6),((16,14),7,13),
      ((18,17),6,9),((14,17),6,13),((26,22),9,12),((17,22),9,13),((22,27),13,12),((27,25),13,14),
      ((21,25),13,12),((25,30),12,14),((27,30),12,14)] 0 0 30 14 ?_ ?_ rfl ?_
  · decide +kernel
  · unfold Bill
    decide +kernel
  · change (([7,5,7,16,7,7,7,7,3,7,7,7,7,7,7] : List ℕ) : Multiset ℕ) = ([3,5,7,7,7,7,7,7,7,7,7,7,7,7,16] : List ℕ)
    exact Multiset.coe_eq_coe.mpr (by decide +kernel)

private theorem block16_0_1_3_5 : UnitBlock 0 1 1 (stock 0 0 1 1 0 1 0 1 0 16) := by
  refine checkedBlock (w := [3,3,3,3,3,3,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (f := [7,5,7,16,7,7,7,7,3,7,7,7,7,1,7,7,7,7,7,7,7]) (k := 21)
    [((0,1),0,1),((1,2),0,2),((0,2),0,1),((2,4),1,2),((4,6),3,2),((4,3),1,3),
      ((1,3),1,2),((3,5),2,3),((5,7),2,4),((6,7),2,3),((7,8),3,4),((5,8),3,4),
      ((8,9),4,4),((9,10),4,5),((9,10),4,5),((10,11),5,5),((11,12),5,6),((12,13),5,7),
      ((11,13),5,6),((13,15),6,7),((15,18),6,8),((15,19),8,7),((18,19),8,9),((19,21),9,7),
      ((21,25),9,10),((25,23),9,11),((25,30),11,10),((30,34),11,11),((34,34),11,13),((30,28),11,10),
      ((23,28),11,12),((23,20),9,12),((20,16),9,14),((18,16),9,6),((16,14),6,14),((12,14),6,7),
      ((14,17),7,14),((21,17),7,10),((17,22),10,14),((22,26),10,15),((28,26),10,12),((26,31),12,15),
      ((31,29),12,16),((29,24),12,17),((20,24),12,14),((24,27),14,17),((22,27),14,15),((27,32),15,17),
      ((32,36),15,18),((36,35),15,19),((31,35),15,16),((35,40),16,19),((40,42),19,19),((40,42),16,19),
      ((36,38),19,18),((42,38),19,16),((38,33),16,18),((29,33),16,17),((33,39),17,18),((39,37),17,20),
      ((32,37),17,18),((37,41),18,20),((39,41),18,20)] 0 0 41 20 ?_ ?_ rfl ?_
  · decide +kernel
  · unfold Bill
    decide +kernel
  · change (([7,5,7,16,7,7,7,7,3,7,7,7,7,1,7,7,7,7,7,7,7] : List ℕ) : Multiset ℕ) = ([1,3,5,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,16] : List ℕ)
    exact Multiset.coe_eq_coe.mpr (by decide +kernel)

private theorem block0 : UnitBlock 0 0 1 (stock 0 0 1 0 0 0 0 0 0 0) := by
  refine checkedBlock (w := [3,3,3,3,3,3,3,3,3,3,3,3]) (f := [7,7,7,7,7,7]) (k := 6)
    [((10,6),1,3),((10,8),1,3),((6,8),1,4),((1,3),2,3),((2,4),2,3),((3,5),2,4),
      ((4,7),2,4),((5,7),2,5),((6,3),3,4),((8,4),3,4),((5,9),4,5),((7,9),4,5),
      ((9,11),5,5),((11,11),5,5),((0,1),0,2),((0,2),0,2),((1,2),0,3)] 0 0 10 1 ?_ ?_ rfl ?_
  · decide +kernel
  · unfold Bill
    decide +kernel
  · change (([7,7,7,7,7,7] : List ℕ) : Multiset ℕ) = ([7,7,7,7,7,7] : List ℕ)
    exact Multiset.coe_eq_coe.mpr (by decide +kernel)

private theorem block4_10_10 : UnitBlock 0 0 1 ([4,10,10] : List ℕ) := by
  refine checkedBlock (w := [3,3,3,3,3,3]) (f := [4,10,10]) (k := 3)
    [((3,4),1,2),((1,0),1,2),((5,2),1,2),((0,2),1,2),((3,1),0,2),((4,5),0,2),
      ((3,5),0,1),((4,1),0,1)] 0 1 2 2 ?_ ?_ rfl ?_
  · decide +kernel
  · unfold Bill
    decide +kernel
  · exact Multiset.coe_eq_coe.mpr (by decide +kernel)

section
variable {a b g i j k l r s p : ℕ}

private theorem step0 (h0 : Plan a b g i j k l r s p) :
    Plan (a+1) b g i j k l r s p := by
  unfold Plan at *
  have hh := glue blockm4 h0
  have hc : charge (a+1) b g i j k l r p = 4 + charge a b g i j k l r p := by
    unfold charge
    omega
  unfold stock bag at hh ⊢
  rw [hc,Multiset.replicate_add]
  simp only [show charge 1 0 0 0 0 0 0 0 0 = 4 by rfl, Multiset.replicate_zero,
    zero_add, add_zero, if_true, eq_self, add_comm, add_left_comm, add_assoc] at hh ⊢
  exact hh

private theorem step1 (h0 : Plan a b g i j k l r s p) :
    Plan a (b+1) g i j k l r s p := by
  unfold Plan at *
  have hh := glue blockm2 h0
  have hc : charge a (b+1) g i j k l r p = 2 + charge a b g i j k l r p := by
    unfold charge
    omega
  unfold stock bag at hh ⊢
  rw [hc,Multiset.replicate_add]
  simp only [show charge 0 1 0 0 0 0 0 0 0 = 2 by rfl, Multiset.replicate_zero,
    add_zero, if_true, eq_self, add_comm, add_left_comm, add_assoc] at hh ⊢
  exact hh

private theorem step2 (h0 : Plan a b g i j k l r s p) :
    Plan a b (g+1) i j k l r s p := by
  unfold Plan at *
  have hh := glue block0 h0
  have hc : charge a b (g+1) i j k l r p = 6 + charge a b g i j k l r p := by
    unfold charge
    omega
  unfold stock bag at hh ⊢
  rw [hc,Multiset.replicate_add]
  simp only [show charge 0 0 1 0 0 0 0 0 0 = 6 by rfl, Multiset.replicate_zero,
    zero_add, add_zero, if_true, eq_self, add_comm, add_left_comm, add_assoc] at hh ⊢
  exact hh

private theorem step3 (h0 : Plan a b g i j k l r s p) :
    Plan a b g (i+2) j k l r s p := by
  unfold Plan at *
  have hh := glue block1_1 h0
  have hc : charge a b g (i+2) j k l r p = 10 + charge a b g i j k l r p := by
    unfold charge
    omega
  unfold stock bag at hh ⊢
  rw [hc,Multiset.replicate_add]
  rw [Multiset.replicate_add]
  simp only [show charge 0 0 0 2 0 0 0 0 0 = 10 by rfl, Multiset.replicate_zero,
    zero_add, add_zero, if_true, eq_self, add_comm, add_left_comm, add_assoc] at hh ⊢
  exact hh

private theorem step4 (h0 : Plan a b g i j k l r s p) :
    Plan a b g i (j+1) k l r s p := by
  unfold Plan at *
  have hh := glue block2 h0
  have hc : charge a b g i (j+1) k l r p = 4 + charge a b g i j k l r p := by
    unfold charge
    omega
  unfold stock bag at hh ⊢
  rw [hc,Multiset.replicate_add]
  rw [Multiset.replicate_add]
  simp only [show charge 0 0 0 0 1 0 0 0 0 = 4 by rfl, Multiset.replicate_zero, Multiset.replicate_one,
    zero_add, add_zero, if_true, eq_self, add_comm, add_left_comm, add_assoc] at hh ⊢
  exact hh

private theorem step5 (h0 : Plan a b g i j k l r s p) :
    Plan a b g i j (k+2) l r s p := by
  unfold Plan at *
  have hh := glue block3_3 h0
  have hc : charge a b g i j (k+2) l r p = 6 + charge a b g i j k l r p := by
    unfold charge
    omega
  unfold stock bag at hh ⊢
  rw [hc,Multiset.replicate_add]
  rw [Multiset.replicate_add]
  simp only [show charge 0 0 0 0 0 2 0 0 0 = 6 by rfl, Multiset.replicate_zero,
    zero_add, add_zero, if_true, eq_self, add_comm, add_left_comm, add_assoc] at hh ⊢
  exact hh

private theorem step6 (h0 : Plan a b g i j k l r s p) :
    Plan a b g i j k (l+1) r s p := by
  unfold Plan at *
  have hh := glue block4 h0
  have hc : charge a b g i j k (l+1) r p = 2 + charge a b g i j k l r p := by
    unfold charge
    omega
  unfold stock bag at hh ⊢
  rw [hc,Multiset.replicate_add]
  rw [Multiset.replicate_add]
  simp only [show charge 0 0 0 0 0 0 1 0 0 = 2 by rfl, Multiset.replicate_zero, Multiset.replicate_one,
    zero_add, add_zero, if_true, eq_self, add_comm, add_left_comm, add_assoc] at hh ⊢
  exact hh

private theorem step7 (h0 : Plan a b g i j k l r s p) :
    Plan a b g i j k l (r+2) s p := by
  unfold Plan at *
  have hh := glue block5_5 h0
  have hc : charge a b g i j k l (r+2) p = 2 + charge a b g i j k l r p := by
    unfold charge
    omega
  unfold stock bag at hh ⊢
  rw [hc,Multiset.replicate_add]
  rw [Multiset.replicate_add]
  simp only [show charge 0 0 0 0 0 0 0 2 0 = 2 by rfl, Multiset.replicate_zero,
    zero_add, add_zero, if_true, eq_self, add_comm, add_left_comm, add_assoc] at hh ⊢
  exact hh

private theorem step8 (h0 : Plan a b g i j k l r s p) :
    Plan a b g i j k l r (s+1) p := by
  unfold Plan at *
  have hh := six h0
  have hc : charge a b g i j k l r p = 0 + charge a b g i j k l r p := by
    unfold charge
    omega
  unfold stock bag at hh ⊢
  rw [hc,Multiset.replicate_add]
  rw [Multiset.replicate_add]
  simp only [Multiset.replicate_zero, Multiset.replicate_one, zero_add, add_comm, add_left_comm, add_assoc] at hh ⊢
  exact hh

private theorem step9 (h0 : Plan a b g i j k l r s 0) :
    Plan a b g i j k l r s 13 := by
  unfold Plan at *
  have hh := glue block13 h0
  have hc : charge a b g i j k l r 13 = 5 + charge a b g i j k l r 0 := by
    unfold charge
    simp only [if_neg (by decide : (13:ℕ) ≠ 0), if_true]
    omega
  unfold stock bag at hh ⊢
  rw [hc,Multiset.replicate_add]
  simp only [show charge 0 0 0 0 0 0 0 0 13 = 5 by rfl, Multiset.replicate_zero,
    zero_add, add_zero, if_true, if_false, eq_self, Nat.reduceEqDiff,
    add_comm, add_left_comm, add_assoc] at hh ⊢
  exact hh

private theorem step10 (h0 : Plan a b g i j k l r s 0) :
    Plan a b g i j k l r s 15 := by
  unfold Plan at *
  have hh := glue block15 h0
  have hc : charge a b g i j k l r 15 = 3 + charge a b g i j k l r 0 := by
    unfold charge
    simp only [if_neg (by decide : (15:ℕ) ≠ 0), if_true]
    omega
  unfold stock bag at hh ⊢
  rw [hc,Multiset.replicate_add]
  simp only [show charge 0 0 0 0 0 0 0 0 15 = 3 by rfl, Multiset.replicate_zero,
    zero_add, add_zero, if_true, if_false, eq_self, Nat.reduceEqDiff,
    add_comm, add_left_comm, add_assoc] at hh ⊢
  exact hh

private theorem step11 (h0 : Plan a b g i j k l r s 0) :
    Plan a b g i j k l r s 17 := by
  unfold Plan at *
  have hh := glue block17 h0
  have hc : charge a b g i j k l r 17 = 1 + charge a b g i j k l r 0 := by
    unfold charge
    simp only [if_neg (by decide : (17:ℕ) ≠ 0), if_true]
    omega
  unfold stock bag at hh ⊢
  rw [hc,Multiset.replicate_add]
  simp only [show charge 0 0 0 0 0 0 0 0 17 = 1 by rfl, Multiset.replicate_zero,
    zero_add, add_zero, if_true, if_false, eq_self, Nat.reduceEqDiff,
    add_comm, add_left_comm, add_assoc] at hh ⊢
  exact hh

private theorem reserve (hi : i ≤ 1) (hk : k ≤ 1) (hr : r ≤ 1)
    (hp : p = 0 ∨ p = 14 ∨ p = 16) :
    Plan 0 0 1 i 0 k 0 r 0 p := by
  rcases hp with rfl | rfl | rfl <;> interval_cases i <;> interval_cases k <;> interval_cases r
  · exact startBlock block0
  · exact startBlock block0_5
  · exact startBlock block0_3
  · exact startBlock block0_3_5
  · exact startBlock block0_1
  · exact startBlock block0_1_5
  · exact startBlock block0_1_3
  · exact startBlock block0_1_3_5
  · exact startBlock block14_0
  · exact startBlock block14_0_5
  · exact startBlock block14_0_3
  · exact startBlock block14_0_3_5
  · exact startBlock block14_0_1
  · exact startBlock block14_0_1_5
  · exact startBlock block14_0_1_3
  · exact startBlock block14_0_1_3_5
  · exact startBlock block16_0
  · exact startBlock block16_0_5
  · exact startBlock block16_0_3
  · exact startBlock block16_0_3_5
  · exact startBlock block16_0_1
  · exact startBlock block16_0_1_5
  · exact startBlock block16_0_1_3
  · exact startBlock block16_0_1_3_5

private theorem partition (hg : 0 < g) (hp : p = 0 ∨ 13 ≤ p ∧ p ≤ 17) :
    Plan a b g i j k l r s p := by
  induction a
  case succ a ih => exact step0 ih
  induction b
  case succ b ih => exact step1 ih
  induction s
  case succ s ih => exact step8 ih
  induction j
  case succ j ih => exact step4 ih
  induction l
  case succ l ih => exact step6 ih
  obtain ⟨g,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hg.ne'
  clear hg
  induction g
  case succ g ih => exact step2 ih
  have hmain : ∀ i k r : ℕ, Plan 0 0 1 i 0 k 0 r 0 p := by
    have HQ : ∀ N : ℕ, ∀ i k r : ℕ, i + k + r = N →
        Plan 0 0 1 i 0 k 0 r 0 p := by
      intro N
      induction N using Nat.strong_induction_on with
      | h N ih =>
        intro i k r hN
        by_cases hi : i ≤ 1
        · by_cases hk : k ≤ 1
          · by_cases hr : r ≤ 1
            · have base := reserve hi hk hr (p := 0) (Or.inl rfl)
              rcases hp with rfl | hp
              · exact base
              obtain ⟨_,_⟩ := hp
              interval_cases p
              · exact step9 base
              · exact reserve hi hk hr (by decide)
              · exact step10 base
              · exact reserve hi hk hr (by decide)
              · exact step11 base
            · rw [show r = r-2+2 by omega]
              exact step7 (ih (i + k + (r-2)) (by omega) i k (r-2) rfl)
          · rw [show k = k-2+2 by omega]
            exact step5 (ih (i + (k-2) + r) (by omega) i (k-2) r rfl)
        · rw [show i = i-2+2 by omega]
          exact step3 (ih ((i-2) + k + r) (by omega) (i-2) k r rfl)
    exact fun i k r => HQ (i + k + r) i k r rfl
  exact hmain i k r
end

private theorem counts (w : List ℕ) (hw : ∀ i ∈ w, 0 < i ∧ i ≤ 7) :
    ∃ i j k l r s v, (w : Multiset ℕ) = bag i j k l r s v ∧
      w.length = i+j+k+l+r+s+v ∧ w.sum = i+2*j+3*k+4*l+5*r+6*s+7*v := by
  induction w with
  | nil => exact ⟨0,0,0,0,0,0,0,rfl,rfl,rfl⟩
  | cons z w ih =>
    rw [List.forall_mem_cons] at hw
    obtain ⟨i,j,k,l,r,s,v,hf,hn,ht⟩ := ih hw.2
    obtain ⟨hz,hu⟩ := hw.1
    rw [List.length_cons,List.sum_cons]
    have eq : ((z :: w : List ℕ) : Multiset ℕ) = {z} + bag i j k l r s v := by
      rw [← hf]
      rfl
    rw [eq]
    interval_cases z
    · refine ⟨i+1,j,k,l,r,s,v,?_,by omega,by omega⟩
      unfold bag
      rw [Multiset.replicate_succ,← Multiset.singleton_add]
      ac_rfl
    · refine ⟨i,j+1,k,l,r,s,v,?_,by omega,by omega⟩
      unfold bag
      rw [Multiset.replicate_succ,← Multiset.singleton_add]
      ac_rfl
    · refine ⟨i,j,k+1,l,r,s,v,?_,by omega,by omega⟩
      unfold bag
      rw [Multiset.replicate_succ,← Multiset.singleton_add]
      ac_rfl
    · refine ⟨i,j,k,l+1,r,s,v,?_,by omega,by omega⟩
      unfold bag
      rw [Multiset.replicate_succ,← Multiset.singleton_add]
      ac_rfl
    · refine ⟨i,j,k,l,r+1,s,v,?_,by omega,by omega⟩
      unfold bag
      rw [Multiset.replicate_succ,← Multiset.singleton_add]
      ac_rfl
    · refine ⟨i,j,k,l,r,s+1,v,?_,by omega,by omega⟩
      unfold bag
      rw [Multiset.replicate_succ,← Multiset.singleton_add]
      ac_rfl
    · refine ⟨i,j,k,l,r,s,v+1,?_,by omega,by omega⟩
      unfold bag
      rw [Multiset.replicate_succ,← Multiset.singleton_add]
      ac_rfl
private theorem schedule {a b g : ℕ} {D : ℕ} {Y : Fin m} {t : Fin m → ℕ}
    {s : List (Fin m)} (ns : s.Nodup) (hy : Y ∈ s)
    (ht : ∀ j, 0 < t j ∧ t j ≤ 7)
    (hg : 0 < g) (hd : (D = 2 ∧ 0 < b ∧ 3 ≤ t Y) ∨ D = 3)
    (eq : (s.map t).sum = 4*a+2*b+6*(s.length+g)) :
    Works a b g (s.map (tag D Y t)) := by
  have good (l : List (Fin m)) : ∀ i ∈ l.map t, 0 < i ∧ i ≤ 7 := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    exact ht j
  rcases hd with ⟨rfl,hb,hty⟩ | rfl
  · let l := s.erase Y
    have ps : s.Perm (Y :: l) := List.perm_cons_erase hy
    have he := (ps.map t).sum_eq
    have hn := ps.length_eq
    simp only [List.map_cons,List.sum_cons,List.length_cons] at he hn
    obtain ⟨i,j,k,o,r,z,v,hf,hl,hs⟩ := counts _ (good l)
    rw [List.length_map] at hl
    have hi := ht Y
    have hp : t Y + 10 ≠ 0 := by omega
    have hv : charge a (b-1) g i j k o r (t Y+10) = v := by
      unfold charge
      rw [if_neg hp]
      omega
    have aux := partition (a := a) (b := b-1) (i := i) (j := j) (k := k)
      (l := o) (r := r) (s := z) (p := t Y+10) hg (by omega)
    unfold Plan stock at aux
    simp only [if_neg hp,hv,show b-1+1 = b by omega,← hf] at aux
    have hm : l.map (tag 2 Y t) = l.map t := by
      apply List.map_congr_left
      intro j hj
      have hne : j ≠ Y := by
        rintro rfl
        exact ns.not_mem_erase hj
      simp [tag,hne]
    rw [Multiset.coe_eq_coe.mpr (ps.map (tag 2 Y t)),List.map_cons,hm]
    rw [add_comm (↑(l.map t) : Multiset ℕ)] at aux
    simpa [tag] using aux
  · obtain ⟨i,j,k,o,r,z,v,hf,hl,hs⟩ := counts _ (good s)
    rw [List.length_map] at hl
    have hv : charge a b g i j k o r 0 = v := by
      unfold charge
      simp only [if_true]
      omega
    have aux := partition (a := a) (b := b) (i := i) (j := j) (k := k)
      (l := o) (r := r) (s := z) (p := 0) hg (Or.inl rfl)
    have hm : tag 3 Y t = t := by funext j; simp [tag]
    rw [hm,hf]
    simpa [Plan,stock,hv] using aux

theorem main : H1 → H2 → OMA.R_arxiv_2008_00573_c2_R1_H2_R1_H1_R1.H1 := by
  intro digon cubic n m e d t x y pos ht sd st gap hm bound mark upper
  let faces := (univ : Finset (Fin m)).toList
  by_cases small : (∀ j, t j ≤ 7) ∨
      (d x = 3 ∧ List.Perm (faces.map t) [4,10,10])
  case neg =>
    have big : ∃ j, 8 ≤ t j := by
      by_contra hn
      exact small (.inl (fun j => Nat.le_of_not_gt (fun h => hn ⟨j,h⟩)))
    rcases mark with h2 | h3
    · exact digon n m e d t x y pos ht sd st gap hm bound h2 big upper
    exact cubic n m e d t x y pos ht sd st gap hm bound h3 big
      (fun hp => small (.inr ⟨h3.1,hp⟩)) upper
  let s := (univ : Finset (Fin n)).toList
  let w := s.map d
  let a := w.count 1
  let b := w.count 2
  let c := e-n
  have good : ∀ i ∈ w, i = 1 ∨ i = 2 ∨ i = 3 := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    have := pos j
    have := bound j
    omega
  have len : w.length = n := by simp [w,s]
  have sm : w.sum = 2*e := (Finset.sum_map_toList univ d).trans sd
  have hh := inventory w good
  have he : 4*a+2*b+6*c = 2*e := by unfold a b c; omega
  have bill : Bill (s.map d) a b c := by
    change Bill w a b c
    exact ⟨good,rfl,rfl,by unfold a c; omega⟩
  have volEq (i) : vol d s i = d i := by
    unfold vol s
    rw [Finset.sum_map_toList]
    simp [h]
  let g := e-n-m
  have hg : 0 < g := by unfold g; omega
  have hc : c = m+g := by unfold c g; omega
  have fm : faces.length = m := by simp [faces]
  have fs : (faces.map t).sum = 2*e := (Finset.sum_map_toList univ t).trans st
  have ns : faces.Nodup := Finset.nodup_toList _
  have hy : y ∈ faces := by simp [faces]
  have dx : d x = 2 ∨ d x = 3 := mark.imp And.left And.left
  have low : d x = 3 → t y ≤ 5 := by omega
  have hd : (d x = 2 ∧ 0 < b ∧ 3 ≤ t y) ∨ d x = 3 := by
    rcases mark with ⟨h1,h2⟩ | h3
    · refine .inl ⟨h1,List.count_pos_iff.mpr ?_,h2⟩
      exact List.mem_map.mpr ⟨x,by simp [s],h1⟩
    exact .inr h3.1
  have ready : (∀ j, 0 < t j ∧ t j ≤ 10) ∧ Works a b g (faces.map (tag (d x) y t)) := by
    rcases small with h7 | ⟨hx,perm⟩
    · exact ⟨fun j => ⟨ht j,by have := h7 j; omega⟩,
        schedule ns hy (fun j => ⟨ht j,h7 j⟩) hg hd (by omega)⟩
    have sm' := perm.sum_eq
    have ln' := perm.length_eq
    simp only [List.length_map,List.length_cons,List.length_nil,List.sum_cons,List.sum_nil] at ln' sm'
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    have gg : g = 1 := by omega
    refine ⟨fun j => ⟨ht j,?_⟩,?_⟩
    · have hj := perm.mem_iff.mp (List.mem_map.mpr ⟨j,by simp [faces],rfl⟩)
      simp at hj
      omega
    have hm' : tag (d x) y t = t := by funext j; simp [tag,hx]
    rw [hm',ha,hb,gg,Multiset.coe_eq_coe.mpr perm]
    exact startBlock block4_10_10
  have done := ready.2 n m d x y t dx low ready.1 faces ns rfl
  have vt : vol t faces = t := by
    funext j
    unfold vol faces
    rw [Finset.sum_map_toList]
    simp [h]
  rw [Multiset.coe_card,List.length_map,fm,← hc,vt,show (y ∈ faces) = True from eq_true hy] at done
  obtain ⟨V,F,h1,h2,h3,h4,h5,h6,h7,_⟩ :=
    pack (x := x) bill (Finset.nodup_toList _) volEq st done
  exact ⟨V,F,h1,h2,h3,h4,h5,h6,h7⟩

end OMA.R_arxiv_2008_00573_c2_R1_H2_R1_H1_R1_H1_R1
