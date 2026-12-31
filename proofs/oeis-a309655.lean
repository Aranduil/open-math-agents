import OMAStatements.S_oeis_a309655
open Finset OMA.S_oeis_a309655
namespace Resta

/-
Giovanni Resta 在 Prime Puzzles 第 18 题给出的反例
https://www.primepuzzles.net/puzzles/puzz_018.htm

用两个上界的素数和确定反例，具体下标取 Nat.count。
Φ x b 对不超过 x 且无小于 b 的素因子的正整数求和。
先对 97 以下的素数递归筛除，再展开两层容斥。筛至 8803 时，
剩余合数都是两个素数之积，按较小素因子分组扣除即可。
位筛只储存奇数。每 8192 位分块，合并至 32 位一组，得到
每组的计数和组内位置和。以 M = 2^32 - 1 为模数，由
(2^32)^i ≡ 1 + M*i (mod M²) 同时提取总计数和组号加权和。
-/
def pt : Nat := 0x898e24f892e23988c622b8896221886e20f882620387ee1f587c61e987961dd875e1c787061b586ce1af8686197865618585f6173857e15b856614f852614184d611384360ff83ee0ef83b60e7838e0c5830e0b982c60ab828608981f607781a6065818e05f814604d811e03380b6029809e01d806e0117ffdff37fadfe77f85fd37eedfb57ebdfa57e75f997e5df917e15f7b7dd5f677d45f4b7d25f397c6df0f7c35f017bf5ef77bbdee37b75ecb7b1dec57b05ebb7ab5ea17a55e8f7a25e7179b5e4f7935e4978f5e2f78ade25785de13782de077805df977d5de1776ddd77715db776cdda77695d9f7665d957625d8775f5d7b75d5d7175a5d637575d53752dd4174fdd3974d5d237485d1b7425cf973cdce17325cb772d5ca5728dc997235c8b7205c737155c4f712dc4570f5c3370b5c2b709dc19704dc096fddbef6f65bd76f45bc56efdba76e75b916e0db7f6dcdb6b6d95b596d55b4f6d1db416cedb376cc5b2f6c95b236c15aff6bedaf36b8dad76b55acf6b25ab96ac5aad6aadaa76a4da896a1da7d69eda6b69a5a516935a3f68d5a2f68b5a236885a176845a05680d9fd67b59db673d9c766d59b166ad9a9668d999665d9936605979656d951652594564cd931646d91563f58f563ad8e5637d8d9635d8d1631d8c162e58b362b58a7627589b623d88561fd87d61dd871619d8556135849610d83b60dd8356075813601d7ff5fd57f35fa57e15f557cb5f257bf5ee57b35e9579f5e6d7955e3577b5ddd7635d757415ccd7275c8d70f5c256f95bdd6ed5bad6e55b856db5b656d35b3d6c35af56b55abd6a95a7d6975a4d67559bd66d59a5655593d64558f563958cd625586d6195855613583d609581d5f7575d5cd57155c156ed5b5566d597564558f560d57f55f556b559d565557d549550d54154f553754ad529549551f545d511542d505539d4e353554cb52f54b752c54a1527d499523547551c546f51ad459513544550ed43350bd421506d3ff4fe53f34fb53eb4f7d3d94f553c34eed3af4e7d39d4e4d3914e2d3874e0537b4db53694d9d35d4d5d34f4d253454d0d3374cb53274c6530d4c1d2fd4b7d2d14b352c14afd2b94ad52b34abd2974a3d27d49e527349c525f494d247490523748c522b48a5223487d21d48351fb47d51ef479d1d747451c5470d1ab469d1a5468519b4635183460516f45a5163457d159451d14544e512d449d115442d10543f50f343c50e743250c142ed0b142bd0a5428d09d424d091421d08541ed07941cd069414503f40f503940ad025408501f403d0033ff4ffb3fbcfe93f64fd33f44fbb3ed4fb33eb4fa73e8cfa13e54f7f3dacf673d6cf593d4cf4f3d34f473d0cf313ca4f253c5cf0d3c2cf073be4eef3bb4edb3b54ed13b0ceb93adceb13a6ce953a3ce8739f4e7539c4e6b3974e59395ce4b38ece3538bce273884e1d385ce0937fcdfd37ccde73794ddb3754dd33734dc9371cdbd36dcdab368cd8d362cd873614d8135e4d693554d4f34fcd3d34b4d2b3484d1f344cd0f340cd0133eccf733c4ceb3394ce3331ccbb32e4cb532ccc9d3254c913224c8331dcc7331b4c61317cc5b3104c3130bcc253044c0b301cbfb2fd4be92f84bdd2f3cbcb2f0cbb92edcb9b2e64b932e34b892decb6f2d94b5d2d5cb512d1cb3f2cb4b292c8cb1b2c54b112c0caf32bc4aed2b9cae52b64acf2b04abd2ad4aab2aa4a9f2a64a972a4ca8b2a14a8129fca7b29d4a6f299ca632984a572924a3d28e4a312884a1f284c9fd27dc9f527bc9eb278c9d9271c9ad26a49a3266c98f262498525dc97125ac95f2564955253c94d252494324d492f24ac925248c91d241c90523e48f523bc8e923848dd236c8cb230c8bf22f48ad229489f226c88321c4869217c85d2164853214484120fc83320a4827208c821205480f20147f71fb47eb1f847db1f4c7cf1f347c91f0c7bb1ed479f1e7478d1e2c7791dcc76d1d847571d547511d3c74b1d147371c9c71f1c4c7091bf46fb1bdc6f11b7c6d91b4c6cd1b146bb1ae46ad1a8c6a11a746851a0c67f19e4665196c655194c64d1924647190463d18bc62b188c61f185c611183460717ec5f3179c5db17545d1173c5cb17245bf16cc5ad16ac5a7167c5991654593163c58115dc5651574557154452f14a4527146c5171454511142c509140c4ff13f44eb13844d5133c4cd131c4c112f44b112a44a31274493122c48111fc469118c45d115444f1124445110c43f10b4427109441b106440f10244070ff43fb0fd43f10f943df0f5c3d10f2c3c70ee43b30eb43a90e843970e3c38b0ddc3730dc436d0d7c35b0d643550d1c33d0cec3370cd432b0ca431d0c4c3050c042f90bd42ef0b9c2e30b742d70b3c2c50af42b30aac2a50a842950a4c28d0a1c2830a0427709ac269099425f0964257094424b090423b08e423308b4223087420b08241fd07dc1f307ac1e7077c1d3073c1cd07241c106ec1b706c41af06941a30664191063418505fc17b05d416f059c161057415b054414b04f413904dc133049411b0464115043c10d041c10103ec0f103bc0e903940e3037c0d3031c0c503040bf02d40b302b40a7028c09d025c095022c089020c07f01c406d01ac06701940610164053013c049011c04300f403b00d402f00ac029009401f0074017004c011003400b001c005000c002
def p (i : Nat) := Nat.land (Nat.shiftRight pt (Nat.mul i 14)) 16383
def normArg (f : Nat → Nat) (n : Nat) : Nat :=
  Nat.casesOn (motive := fun _ => Nat) (Nat.add n 1) 0 f

def rs (f : Nat → Nat) (d : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat)
    (fun l n => bif Nat.beq n 0 then 0 else f l)
    (fun _ recu l n =>
      bif Nat.ble n 1 then (bif Nat.beq n 0 then 0 else f l) else
        let k := Nat.shiftRight n 1
        Nat.add (recu l k) (recu (Nat.add l k) (Nat.sub n k))) d

def ones (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1
def rep (d n : Nat) : Nat := Nat.div (ones (Nat.mul d n)) (ones d)
def mask (d : Nat) : Nat := Nat.mul (ones d) (rep (Nat.mul 2 d) (Nat.div 8192 (Nat.mul 2 d)))
def cc (d a : Nat) :=
  Nat.add (Nat.land a (mask d)) (Nat.land (Nat.shiftRight a d) (mask d))
def ww (d a b : Nat) :=
  Nat.add (cc d b) (Nat.mul d (Nat.land (Nat.shiftRight a d) (mask d)))
def tot (off s : Nat) : Nat :=
  let c1 := cc 1 s
  let w1 := ww 1 s 0
  let c2 := cc 2 c1
  let w2 := ww 2 c1 w1
  let c3 := cc 4 c2
  let w3 := ww 4 c2 w2
  let c4 := cc 8 c3
  let w4 := ww 8 c3 w3
  let c := Nat.mod (cc 16 c4) 18446744065119617025
  let w := Nat.mod (ww 16 c4 w4) 4294967295
  Nat.add (Nat.add (Nat.mul off (Nat.mod c 4294967295)) (Nat.mul 64 (Nat.div c 4294967295))) (Nat.mul 2 w)

lemma normArg_eq (f : ℕ → ℕ) (n : ℕ) : normArg f n = f n := by rfl

lemma rep_eq {d : ℕ} (hd : 0 < d) (n : ℕ) :
    rep d n = ∑ i ∈ range n, 2^(d*i) := by
  change ((1 <<< (d*n))-1)/((1 <<< d)-1) = _
  simp only [Nat.shiftLeft_eq, one_mul]
  simp_rw [pow_mul]
  exact (Nat.geomSum_eq (Nat.le_self_pow hd.ne' 2) n).symm

lemma chunks (f : ℕ → ℕ) (k n : ℕ) :
    (∑ i ∈ range (k*n), f i) =
      ∑ j ∈ range n, ∑ i ∈ range k, f (k*j+i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

def pack (d n : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range n, f i * 2^(d*i)

lemma pack_cons (d n : ℕ) (f : ℕ → ℕ) :
    pack d (n+1) f = f 0 + 2^d * pack d n (fun i => f (i+1)) := by
  unfold pack
  rw [sum_range_succ', add_comm, mul_sum]
  simp only [mul_zero, pow_zero, mul_one, Nat.mul_succ, pow_add]
  congr 1
  apply sum_congr rfl
  intros
  ring

lemma pack_mask (d n : ℕ) (f g : ℕ → ℕ)
    (hf : ∀ i, f i < 2^d) (hg : ∀ i, g i < 2^d) :
    (pack d n f &&& pack d n g) = pack d n (fun i => f i &&& g i) := by
  induction n generalizing f g with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack_cons,pack_cons,pack_cons]
    refine (Nat.mod_add_div _ (2^d)).symm.trans ?_
    rw [Nat.and_mod_two_pow, Nat.and_div_two_pow]
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (hf _), Nat.mod_eq_of_lt (hg _),
      Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt (hf _), Nat.div_eq_of_lt (hg _), zero_add, zero_add,
      ih _ _ (fun _ => hf _) (fun _ => hg _)]

lemma split_pack (d n : ℕ) (f : ℕ → ℕ) :
    pack d (2*n) f =
    pack (2*d) n (fun i => f (2*i) + 2^d * f (2*i+1)) := by
  unfold pack
  rw [chunks]
  apply sum_congr rfl
  intro i _
  rw [sum_range_succ, sum_range_one, add_zero, mul_add, mul_one, pow_add,
    show d*(2*i) = 2*d*i by ring]
  ring

lemma odd_pack (d n : ℕ) (f : ℕ → ℕ) (hf : ∀ i, f i < 2^d) :
    pack d (2*n) f >>> d =
    pack (2*d) n (fun i => f (2*i+1) + 2^d * (if i+1<n then f (2*(i+1)) else 0)) := by
  rw [Nat.shiftRight_eq_div_pow]
  cases n with
  | zero => simp [pack]
  | succ n =>
    rw [show 2*(n+1) = (2*n+1)+1 by omega, pack_cons, Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt (hf 0), zero_add]
    let g := fun i => if i<2*n+1 then f (i+1) else 0
    have e : pack d (2*n+1) (fun i => f (i+1)) = pack d (2*(n+1)) g := by
      rw [show 2*(n+1) = (2*n+1)+1 by omega]
      unfold pack
      rw [sum_range_succ _ (2*n+1), show g (2*n+1) = 0 by simp [g], zero_mul, add_zero]
      exact sum_congr rfl fun i hi => by simp only [g,if_pos (mem_range.mp hi)]
    rw [e,split_pack]
    apply sum_congr rfl
    intro i hi
    have : i < n+1 := mem_range.mp hi
    simp only [g, if_pos (show 2*i<2*n+1 by omega),show (2*i+1<2*n+1) = (i+1<n+1) by apply propext; omega,
      show 2*i+1+1 = 2*(i+1) by omega]

lemma low_pack (d n : ℕ) (f g : ℕ → ℕ)
    (hd : 0<d) (hn : 2*d*n = 8192) (hf : ∀ i, f i < 2^d) (hg : ∀ i, g i < 2^d) :
    (pack (2*d) n (fun i => f i + 2^d*g i) &&& mask d) = pack (2*d) n f := by
  have hm : mask d = pack (2*d) n (fun _ => 2^d-1) := by
    change ((1 <<< d)-1)*rep (2*d) (8192/(2*d)) = _
    rw [← hn, Nat.mul_div_cancel_left _ (by omega), rep_eq (by omega)]
    simp [Nat.shiftLeft_eq, pack, mul_sum]
  rw [hm, pack_mask]
  · apply sum_congr rfl
    intro i _
    dsimp only
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf i)]
  · intro i
    rw [two_mul, pow_add]
    exact lt_of_lt_of_le (show f i + 2^d * g i < 2^d * (g i+1) by
      rw [Nat.mul_succ]; have := hf i; omega) (Nat.mul_le_mul_left _ (hg i))
  · intro i
    have : 2^d ≤ (2:ℕ)^(2*d) := Nat.pow_le_pow_right (by omega) (by omega)
    have : 0 < (2:ℕ)^d := by positivity
    omega

lemma split_bits (d n : ℕ) (f : ℕ → ℕ) (hd : 0<d) (hn : 2*d*n = 8192)
    (hf : ∀ i, f i < 2^d) :
    (pack d (2*n) f &&& mask d) = pack (2*d) n (fun i => f (2*i)) ∧
    ((pack d (2*n) f >>> d) &&& mask d) = pack (2*d) n (fun i => f (2*i+1)) := by
  constructor
  · rw [split_pack]
    exact low_pack _ _ _ _ hd hn (fun i => hf _) (fun i => hf _)
  · rw [odd_pack d n f hf]
    apply low_pack _ _ _ _ hd hn (fun i => hf _)
    intro i
    split
    · exact hf _
    · positivity

def ct (f : ℕ → ℕ) (d i : ℕ) := ∑ r ∈ range d, f (d*i+r)
def wt (f : ℕ → ℕ) (d i : ℕ) := ∑ r ∈ range d, r * f (d*i+r)

lemma ct_pair (f : ℕ → ℕ) (d i : ℕ) :
    ct f (2*d) i = ct f d (2*i) + ct f d (2*i+1) := by
  unfold ct
  rw [two_mul,sum_range_add]
  simp only [show (d+d)*i=d*(2*i) by ring,show d*(2*i+1)=d*(2*i)+d by ring, add_assoc]

lemma wt_pair (f : ℕ → ℕ) (d i : ℕ) :
    wt f (2*d) i = wt f d (2*i) + wt f d (2*i+1) + d*ct f d (2*i+1) := by
  unfold wt ct
  rw [two_mul,sum_range_add,add_assoc,mul_sum,← sum_add_distrib]
  simp only [show (d+d)*i=d*(2*i) by ring,show d*(2*i+1)=d*(2*i)+d by ring, add_assoc,
    add_mul,add_comm (d * _) (_ * _),sum_add_distrib]

lemma ct_le (f : ℕ → ℕ) (hf : ∀ i, f i ≤ 1) (d i : ℕ) : ct f d i ≤ d := by
  simpa [ct] using (sum_le_sum (s:=range d) (f:=fun r => f (d*i+r)) (g:=fun _ => 1)
    fun r _ => hf _)

lemma wt_le (f : ℕ → ℕ) (hf : ∀ i, f i ≤ 1) (d i : ℕ) : wt f d i ≤ d*(d-1) := by
  unfold wt
  calc
    _ ≤ ∑ _r ∈ range d, (d-1) := by
      apply sum_le_sum
      intro r hr
      exact (Nat.mul_le_mul_left _ (hf _)).trans (by have := mem_range.mp hr; omega)
    _ = _ := by simp

def OK (f : ℕ → ℕ) (d n c w : ℕ) : Prop :=
  c = pack d n (ct f d) ∧ w = pack d n (wt f d)

lemma next {f : ℕ → ℕ} {d n c w : ℕ} (hf : ∀ i, f i ≤ 1)
    (hd : 0<d ∧ d<2^d ∧ d*(d-1)<2^d ∧ 2*d*n=8192) (e : OK f d (2*n) c w) :
    OK f (2*d) n (cc d c) (ww d c w) := by
  obtain ⟨rfl,rfl⟩ := e
  obtain ⟨a,b⟩ := split_bits d n (ct f d) hd.1 hd.2.2.2
    (fun i => lt_of_le_of_lt (ct_le f hf _ i) hd.2.1)
  obtain ⟨x,y⟩ := split_bits d n (wt f d) hd.1 hd.2.2.2
    (fun i => lt_of_le_of_lt (wt_le f hf _ i) hd.2.2.1)
  unfold OK ww cc

  constructor
  · change (pack d (2*n) (ct f d) &&& mask d) + ((pack d (2*n) (ct f d) >>> d) &&& mask d) = _
    rw [a,b]
    simp only [pack, ct_pair, add_mul, sum_add_distrib]
  · change (pack d (2*n) (wt f d) &&& mask d) + ((pack d (2*n) (wt f d) >>> d) &&& mask d) + d * ((pack d (2*n) (ct f d) >>> d) &&& mask d) = _
    rw [x,y,b]
    simp only [pack, wt_pair, add_mul, sum_add_distrib, mul_sum, mul_assoc]

lemma power_residue (i : ℕ) :
    (2:ℕ)^(32*i) ≡ 1 + 4294967295*i [MOD 18446744065119617025] := by
  induction i with
  | zero => simp [Nat.ModEq]
  | succ i ih =>
    rw [Nat.mul_succ,pow_add]
    refine (ih.mul_right _).trans ?_
    rw [show (1+4294967295*i)*2^32 = 18446744065119617025*i + (1+4294967295*(i+1)) by ring]
    exact Nat.ModEq.modulus_mul_add

lemma unpackC (f : ℕ → ℕ) (n : ℕ) :
    pack 32 n f ≡ (∑ i ∈ range n, f i) + 4294967295 * (∑ i ∈ range n, i*f i)
      [MOD 18446744065119617025] := by
  unfold pack
  induction n with
  | zero => simp [Nat.ModEq]
  | succ n ih =>
    simp only [sum_range_succ]
    refine (ih.add ((power_residue n).mul_left (f n))).trans ?_
    unfold Nat.ModEq
    congr 1
    ring

lemma unpackW (f : ℕ → ℕ) (n : ℕ) :
    pack 32 n f ≡ ∑ i ∈ range n, f i [MOD 4294967295] := by
  refine ((unpackC f n).of_dvd (by decide : 4294967295 ∣ 18446744065119617025)).trans ?_
  simp [Nat.ModEq]

def bitv (s i : ℕ) := if s.testBit i then 1 else 0
lemma bitv_le (s i : ℕ) : bitv s i ≤ 1 := by unfold bitv; split <;> decide
lemma bitpack (s n : ℕ) (h : s < 2^n) : pack 1 n (bitv s) = s := by
  induction n generalizing s with
  | zero => simp only [pow_zero] at h; simp [pack, show s = 0 by omega]
  | succ n ih =>
    rw [pack_cons, pow_one, show bitv s 0 = s%2 by simp [bitv]; split <;> omega,
      show (fun i => bitv s (i+1)) = bitv (s/2) by funext i; simp [bitv,Nat.testBit_add_one],
      ih _ (by rw [pow_succ] at h; omega), Nat.mod_add_div]

set_option maxHeartbeats 1200000 in
lemma tot_ok (off s : ℕ) (hs : s < 2^8192) :
    tot off s = ∑ i ∈ range 8192, (off+2*i) * bitv s i := by
  let f := bitv s
  have hf := bitv_le s
  have h0 : OK f 1 8192 s 0 := by
    constructor
    · rw [show ct f 1 = f by funext i; simp [ct]]
      exact (bitpack s _ hs).symm
    · simp [wt,pack]
  have h1 := next (n:=4096) hf (by decide) h0
  have h2 := next (n:=2048) hf (by decide) h1
  have h3 := next (n:=1024) hf (by decide) h2
  have h4 := next (n:=512) hf (by decide) h3
  have h5 := next (n:=256) hf (by decide) h4
  let C := ∑ i ∈ range 256, ct f 32 i
  let D := ∑ i ∈ range 256, i * ct f 32 i
  let E := ∑ i ∈ range 256, wt f 32 i
  have hc : C ≤ 256*32 := by
    simpa using (sum_le_sum (s:=range 256) (f:=ct f 32) (g:=fun _ => 32)
      fun i _ => ct_le _ hf _ i)
  have hd : D ≤ 256*(256*32) := by
    simpa using (sum_le_sum (s:=range 256) (f:=fun i => i*ct f 32 i) (g:=fun _ => 256*32)
      fun i hi => Nat.mul_le_mul (mem_range.mp hi).le (ct_le _ hf _ i))
  have he : E ≤ 256*(32*31) := by
    simpa using (sum_le_sum (s:=range 256) (f:=wt f 32) (g:=fun _ => 32*31)
      fun i _ => wt_le _ hf 32 i)
  have ec : pack 32 256 (ct f 32) % 18446744065119617025 = C + 4294967295*D :=
    Eq.trans (unpackC (ct f 32) 256) (Nat.mod_eq_of_lt (by omega : C + 4294967295*D < 18446744065119617025))
  have ew : pack 32 256 (wt f 32) % 4294967295 = E :=
    Eq.trans (unpackW (wt f 32) 256) (Nat.mod_eq_of_lt (by omega : E < 4294967295))
  let c1 := cc 1 s
  let w1 := ww 1 s 0
  let c2 := cc 2 c1
  let w2 := ww 2 c1 w1
  let c3 := cc 4 c2
  let w3 := ww 4 c2 w2
  let c4 := cc 8 c3
  let w4 := ww 8 c3 w3
  let c := cc 16 c4 % 18446744065119617025
  change off * (c % 4294967295) + 64*(c/4294967295) + 2*(ww 16 c4 w4 % 4294967295) =
    ∑ i ∈ range (32*256), (off+2*i)*f i
  have hc' : c = C + 4294967295*D := congrArg (· % 18446744065119617025) h5.1 |>.trans ec
  have hw' : ww 16 c4 w4 % 4294967295 = E := congrArg (· % 4294967295) h5.2 |>.trans ew
  rw [hc', hw', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : C < 4294967295),
    Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (by omega : C < 4294967295), zero_add,
    chunks]
  dsimp [C,D,E,ct,wt]
  simp only [mul_sum]
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intros
  ring

def scan (f : ℕ → ℕ) (n : ℕ) := Nat.rec (motive := fun _ => ℕ) 0 (fun i a => Nat.add a (f i)) n

def scans (f : ℕ → ℕ) (n : ℕ) :=
  let j := Nat.div n 64
  Nat.add (scan (fun k => scan (fun i => f (Nat.add (Nat.mul k 64) i)) 64) j)
    (normArg (fun k => scan (fun i => f (Nat.add (Nat.mul k 64) i)) (Nat.mod n 64)) j)

def slice (s w j : ℕ) := Nat.land (Nat.shiftRight s (Nat.mul w j)) (ones w)
def tile (s i : ℕ) :=
  let t := normArg (slice s 524288) (Nat.div i 64)
  slice t 8192 (Nat.mod i 64)
def piece (s k r : ℕ) :=
  tot (Nat.add (Nat.mul 16384 k) 1) (Nat.land (normArg (tile s) k) (ones r))
def first (s n : ℕ) :=
  Nat.add (scans (fun i => piece s i 8192) (Nat.div n 8192))
    (piece s (Nat.div n 8192) (Nat.mod n 8192))

lemma scan_eq (f : ℕ → ℕ) (n : ℕ) : scan f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [scan]
  | succ n ih => rw [sum_range_succ, ← ih]; rfl

lemma scans_eq (f : ℕ → ℕ) (n : ℕ) : scans f n = ∑ i ∈ range n, f i := by
  change scan (fun k => scan (fun i => f (k*64+i)) 64) (n/64) +
    normArg (fun k => scan (fun i => f (k*64+i)) (n%64)) (n/64) = _
  rw [normArg_eq]
  simp only [scan_eq,mul_comm _ 64]
  rw [← chunks,← sum_range_add, Nat.div_add_mod]

lemma slice_bit (s w j i : ℕ) (hi : i<w) :
    (slice s w j).testBit i = s.testBit (w*j+i) := by
  change ((s >>> (w*j)) &&& (1 <<< w) - 1).testBit i = _
  simp [Nat.shiftLeft_eq, hi]

lemma tile_bit (s j i : ℕ) (hi : i<8192) :
    (tile s j).testBit i = s.testBit (8192*j+i) := by
  change (slice (normArg (slice s 524288) (j/64)) 8192 (j%64)).testBit i = _
  rw [slice_bit _ _ _ _ hi,normArg_eq,slice_bit _ _ _ _ (by omega)]
  congr 1
  omega

def value (s i : ℕ) := (2*i+1) * bitv s i

lemma piece_eq (s k r : ℕ) (hr : r ≤ 8192) :
    piece s k r = ∑ i ∈ range r, value s (8192*k+i) := by
  change tot (16384*k+1) (normArg (tile s) k &&& (1 <<< r) - 1) = _
  rw [normArg_eq,Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod,tot_ok _ _
    ((Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le (Nat.pow_le_pow_right (by decide) hr))]
  symm
  refine sum_subset_zero_on_sdiff (range_mono hr) ?_ ?_
  · intro i hi
    simp only [mem_sdiff,mem_range] at hi
    simp [bitv, Nat.testBit_mod_two_pow,hi.2]
  · intro i hi
    have hi' := mem_range.mp hi
    simp only [value,bitv,Nat.testBit_mod_two_pow,decide_eq_true hi', Bool.true_and,
      tile_bit _ _ _ (lt_of_lt_of_le hi' hr), show 2*(8192*k+i)+1 = 16384*k+1+2*i by ring]

lemma first_eq (s n : ℕ) : first s n = ∑ i ∈ range n, value s i := by
  change scans (fun i => piece s i 8192) (n/8192) + piece s (n/8192) (n%8192) = _
  rw [scans_eq,piece_eq _ _ _ (by omega)]
  simp_rw [fun k => piece_eq s k 8192 le_rfl]
  rw [← chunks,← sum_range_add, Nat.div_add_mod]

lemma rs_eq (f : ℕ → ℕ) (d l n : ℕ) (h : n ≤ 2^d) :
    rs f d l n = ∑ i ∈ range n, f (l+i) := by
  induction d generalizing l n with
  | zero =>
    have : n = 0 ∨ n = 1 := by rw [pow_zero] at h; omega
    rcases this with rfl|rfl <;> simp [rs,cond_eq_ite]
  | succ d ih =>
    change (bif Nat.ble n 1 then (bif Nat.beq n 0 then 0 else f l)
      else rs f d l (n >>> 1) + rs f d (l+(n >>> 1)) (n-(n >>> 1))) = _
    by_cases hn : n ≤ 1
    · rcases (show n = 0 ∨ n = 1 by omega) with rfl|rfl <;> simp [cond_eq_ite]
    simp only [cond_eq_ite, Nat.ble_eq, if_neg hn, Nat.shiftRight_one]
    rw [pow_succ] at h
    rw [ih _ _ (by omega), ih _ _ (by omega)]
    have e := sum_range_add (fun i => f (l+i)) (n/2) (n-n/2)
    rw [Nat.add_sub_of_le (by omega : n/2 ≤ n)] at e
    simpa only [add_assoc] using e.symm

lemma rs_zero (f : ℕ → ℕ) (d n : ℕ) (h : n ≤ 2^d) :
    rs f d 0 n = 0 ↔ ∀ i < n, f i = 0 := by
  rw [rs_eq _ _ _ _ h]
  simp

def trial (n k : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true
    (fun i prev =>
      bif Nat.beq (Nat.mod n (Nat.sub 94 i)) 0 then Nat.beq n (Nat.sub 94 i) && prev
      else prev) k

lemma trial_ok (n k : ℕ) :
    trial n k = true ↔ ∀ i < k, 94-i ∣ n → n = 94-i := by
  induction k with
  | zero => simp [trial]
  | succ k ih =>
    change (bif Nat.beq (n%(94-k)) 0 then Nat.beq n (94-k) && trial n k else trial n k) = true ↔ _
    simp only [Nat.forall_lt_succ_right, cond_eq_ite, Nat.beq_eq]
    by_cases h : 94-k ∣ n
    · have e := Nat.mod_eq_zero_of_dvd h
      simp [Nat.beq_eq, e, h, ih, and_comm]
    · rw [if_neg (mt Nat.dvd_of_mod_eq_zero h)]
      simp [h, ih]

lemma prime_test {n : ℕ} (hn : 2 ≤ n) (hl : n ≤ 8803) :
    trial n 93 = true ↔ n.Prime := by
  rw [trial_ok]
  constructor
  · intro h
    apply Nat.prime_def_le_sqrt.mpr
    refine ⟨hn, ?_⟩
    intro m hm hsq hmd
    have h2 := (Nat.le_sqrt.mp hsq)
    have : m < 95 := by nlinarith
    have := h (94-m) (by omega) (by rwa [show 94-(94-m) = m by omega])
    rw [show 94-(94-m) = m by omega] at this
    nlinarith
  · intro h i _ hi
    exact ((Nat.prime_def.mp h).2 _ hi |>.resolve_left (by omega)).symm

def badGap (i : ℕ) : ℕ :=
  let q := p i
  let r := p (Nat.add i 1)
  bif Nat.ble 2 q && Nat.ble (Nat.add q 1) r && Nat.ble r 8803 && trial q 93 then
    rs (fun j => bif trial (Nat.add (Nat.add q 1) j) 93 then 1 else 0)
      6 0 (Nat.sub r (Nat.add q 1)) + (bif Nat.ble (Nat.sub r (Nat.add q 1)) 64 then 0 else 1)
  else 1

set_option maxHeartbeats 0 in

private def tableCheck : rs badGap 11 0 1095 = 0 := by decide +kernel


lemma gap {i : ℕ} (hi : i < 1095) :
    (p i).Prime ∧ p i < p (i+1) ∧ p (i+1) ≤ 8803 ∧
    ∀ q : ℕ, (q.Prime → p i < q → p (i+1) ≤ q) := by
  have h := (rs_zero badGap 11 1095 (by decide)).mp tableCheck i hi
  let a := p i
  let b := p (i+1)
  let f := fun j => bif trial (a+1+j) 93 then 1 else 0
  change (bif Nat.ble 2 a && Nat.ble (a+1) b && Nat.ble b 8803 && trial a 93
    then rs f 6 0 (b-(a+1)) + (bif Nat.ble (b-(a+1)) 64 then 0 else 1) else 1) = 0 at h
  simp only [cond_eq_ite] at h
  split at h
  next e =>
    simp only [Bool.and_eq_true, Nat.ble_eq] at e
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := e
    have hl : b-(a+1) ≤ 2^6 := by
      split at h
      next e => exact by simpa using e
      next => omega
    have hz : rs f 6 0 (b-(a+1)) = 0 := by omega
    refine ⟨(prime_test h1 (by omega)).mp h4,h2,h3,?_⟩
    intro q hq hlt
    change a < q at hlt
    change b ≤ q
    by_contra h5
    have hy := (rs_zero f _ _ hl).mp hz (q-(a+1)) (by omega)
    dsimp [f] at hy
    rw [Nat.add_sub_of_le hlt, (prime_test hq.two_le (by omega)).mpr hq] at hy
    contradiction
  next => contradiction

def multiples (keep : Bool) (L d : ℕ) :=
  Nat.shiftLeft (rep d (Nat.add (Nat.div L d) 1))
    (Nat.add (Nat.div d 2) (bif keep then d else 0))

def strikes (keep : Bool) (L a : ℕ) :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun j prev =>
    bif Nat.beq j 0 then 0 else Nat.lor prev (multiples keep L (p j))) a

def sieve (keep : Bool) (L a : ℕ) :=
  Nat.xor (strikes keep L a) (ones L)

lemma p0 : p 0 = 2 := by decide +kernel
lemma pa : p 1095 = 8803 := by decide +kernel
lemma pb : p 24 = 97 := by decide +kernel

lemma pm {i j : ℕ} (h : i<j) (hj : j ≤ 1095) : p i < p j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have e := (gap (i:=j) (by omega)).2.1
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl | t
    · exact e
    · exact (ih t (by omega)).trans e

lemma p2 {i : ℕ} (hi : i ≤ 1095) : 2 ≤ p i := by
  rcases Nat.eq_zero_or_pos i with rfl|h
  · exact p0.ge
  exact p0.ge.trans (pm h hi).le

lemma cover {a q : ℕ} (ha : a ≤ 1095) (hq : q.Prime) :
    q < p a ↔ ∃ i < a, p i = q := by
  refine ⟨fun h => ?_,fun ⟨i,hi,e⟩ => e ▸ pm hi ha⟩
  induction a with
  | zero => rw [p0] at h; exact (not_lt.mpr hq.two_le h).elim
  | succ a ih =>
    rcases lt_trichotomy q (p a) with lt|eq|gt
    · obtain ⟨i,hi,e⟩ := ih (by omega) lt
      exact ⟨i,by omega,e⟩
    · exact ⟨a,by omega,eq.symm⟩
    · exact (not_lt.mpr ((gap (i:=a) (by omega)).2.2.2 q hq gt) h).elim

lemma bit_rep {d n i : ℕ} (hd : 0 < d) (hi : i < d*n) :
    (rep d n).testBit i = true ↔ d ∣ i := by
  rw [rep_eq hd]
  induction n generalizing i with
  | zero => simp at hi
  | succ n ih =>
    rw [sum_range_succ',mul_zero,pow_zero]
    simp_rw [Nat.mul_succ, pow_add, mul_comm _ ((2:ℕ)^d)]
    rw [← mul_sum, Nat.testBit_two_pow_mul_add _ (Nat.one_lt_two_pow hd.ne')]
    rw [Nat.mul_succ] at hi
    split
    next h =>
      rw [Nat.testBit_one_eq_true_iff_self_eq_zero]
      exact ⟨fun e => e ▸ dvd_zero d, fun h' => by
        by_contra ne; exact not_le.mpr h (Nat.le_of_dvd (Nat.pos_of_ne_zero ne) h')⟩
    next h =>
      rw [ih (by omega)]
      exact ⟨fun t => by simpa [Nat.sub_add_cancel (le_of_not_gt h)] using dvd_add t (dvd_refl d), fun t => Nat.dvd_sub t dvd_rfl⟩

lemma bit_mult {d i L : ℕ} (hp : d.Prime) (h2 : 2 < d) (hi : i<L) (keep : Bool) :
    (multiples keep L d).testBit i = true ↔
      d ∣ 2*i+1 ∧ (keep = true → 2*i+1 ≠ d) := by
  have ho : 2*(d/2)+1 = d := by have := hp.eq_two_or_odd; omega
  have hl : L < d*(L/d+1) := by
    rw [Nat.mul_succ]
    have := Nat.mod_add_div L d
    have := Nat.mod_lt L hp.pos
    omega
  have hd : d ∣ 2*i+1 ↔ d/2 ≤ i ∧ d ∣ i-d/2 := by
    constructor
    · intro e
      have hh := Nat.le_of_dvd (show 0<2*i+1 by omega) e
      have h : d ∣ 2*(i-d/2) := by rw [show 2*(i-d/2) = 2*i+1-d by omega]; exact Nat.dvd_sub e dvd_rfl
      refine ⟨by omega,(hp.dvd_mul.mp h).resolve_left fun k => ?_⟩
      exact not_le.mpr h2 (Nat.le_of_dvd (by decide) k)
    · rintro ⟨h,k⟩
      rw [show 2*i+1 = 2*(i-d/2)+d by omega]
      exact dvd_add (dvd_mul_of_dvd_right k _) dvd_rfl
  change ((rep d (L/d+1) <<< (d/2+(bif keep then d else 0))).testBit i = true) ↔ _
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,bit_rep hp.pos (by omega),hd]
  cases keep
  · simp
  · simp only [forall_const, cond_true]
    constructor
    · rintro ⟨ha,hb⟩
      rw [show i-(d/2+d)=i-d/2-d by omega] at hb
      exact ⟨⟨by omega,by rw [← Nat.sub_add_cancel (show d ≤ i-d/2 by omega)]; exact dvd_add hb dvd_rfl⟩,by omega⟩
    · rintro ⟨⟨ha,hb⟩,hc⟩
      have := Nat.le_of_dvd (show 0 < i - d/2 by omega) hb
      exact ⟨by omega, by rw [show i-(d/2+d)=i-d/2-d by omega]; exact Nat.dvd_sub hb dvd_rfl⟩

def Rough (b n : ℕ) : Prop := ∀ q : ℕ, q.Prime → q ∣ n → b ≤ q

lemma bit_strikes {a L i : ℕ} (ha : a ≤ 1095) (hi : i<L) (keep : Bool) :
    (strikes keep L a).testBit i = true ↔
    ∃ j < a, p j ∣ 2*i+1 ∧ (keep = true → 2*i+1 ≠ p j) := by
  induction a with
  | zero => simp [strikes]
  | succ a ih =>
    change ((bif Nat.beq a 0 then 0 else strikes keep L a ||| multiples keep L (p a)).testBit i = true) ↔ _
    by_cases h : a = 0
    · subst a
      simp [p0, show ¬2 ∣ 2*i+1 by omega]
    simp only [cond_eq_ite,Nat.beq_eq,if_neg h,Nat.testBit_or,Bool.or_eq_true,
      ih (by omega),bit_mult (gap (i:=a) (by omega)).1 (by rw [← p0]; exact pm (by omega) (by omega)) hi,
      Nat.exists_lt_succ_right]

lemma bit_sieve {a L i : ℕ} (ha : a ≤ 1095) (hi : i<L) (keep : Bool) :
    (sieve keep L a).testBit i = true ↔
    Rough (p a) (2*i+1) ∨ (keep = true ∧ (2*i+1).Prime) := by
  change ((strikes keep L a ^^^ (1 <<< L)-1).testBit i = true) ↔ _
  rw [Nat.testBit_xor, Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true hi]
  have h := bit_strikes ha hi keep
  let n := 2*i+1
  have e : ¬ (strikes keep L a).testBit i = true ↔
      Rough (p a) n ∨ (keep = true ∧ n.Prime) := by
    rw [h]
    constructor
    · intro h'
      by_cases hh : keep = true ∧ n.Prime
      · exact Or.inr hh
      left
      intro q hq hd
      by_contra! lt
      obtain ⟨j,hj,rfl⟩ := (cover ha hq).mp lt
      exact h' ⟨j,hj,hd,fun hk en => hh ⟨hk, by change Nat.Prime (2*i+1); rwa [en]⟩⟩
    · rintro (hr|⟨hk,hn⟩) ⟨j,hj,hd,he⟩
      · exact not_lt.mpr (hr _ (gap (i:=j) (by omega)).1 hd) (pm hj ha)
      · exact he hk (((Nat.prime_def.mp hn).2 _ hd).resolve_left
          (by have := p2 (i:=j) (by omega); omega)).symm
  rw [← e]
  cases (strikes keep L a).testBit i <;> simp

open scoped Classical
noncomputable def R (x b : ℕ) := {n ∈ Icc 1 x | Rough b n}
noncomputable def Φ (x b : ℕ) := ∑ n ∈ R x b, n
def primes (x : ℕ) := {n ∈ range (x+1) | Nat.Prime n}
def P (x : ℕ) := ∑ n ∈ primes x, n

lemma mr {n x b : ℕ} : n ∈ R x b ↔ 1 ≤ n ∧ n ≤ x ∧ Rough b n := by
  simp [R,and_assoc]
lemma mp' {n x : ℕ} : n ∈ primes x ↔ n ≤ x ∧ n.Prime := by
  simp [primes]

lemma rough_prime {b n : ℕ} (h : n.Prime) : Rough b n ↔ b ≤ n := by
  refine ⟨fun t => t n h dvd_rfl, fun t q hq hd => ?_⟩
  rwa [((Nat.prime_def.mp h).2 _ hd).resolve_left hq.ne_one]

lemma short {x b n : ℕ} (hx : x < b*b) (hn : n ≤ x) (hpos : 0<n) (h : Rough b n) :
    n = 1 ∨ n.Prime := by
  by_cases he : n = 1
  · exact Or.inl he
  right
  by_contra np
  have hh := h _ (Nat.minFac_prime he) (Nat.minFac_dvd n)
  have := Nat.minFac_sq_le_self hpos np
  rw [sq] at this
  exact not_le.mpr hx ((Nat.mul_le_mul hh hh).trans (this.trans hn))

lemma short_phi {x b : ℕ} (hx : x < b*b) (hp : 0<x) (hb : 2 ≤ b) :
    Φ x b = 1 + (P x - P (b-1)) := by
  have e : R x b = insert 1 (primes x \ primes (b-1)) := by
    ext n
    rw [mr,mem_insert,mem_sdiff,mp',mp']
    constructor
    · rintro ⟨hn,hl,hr⟩
      rcases short hx hl hn hr with rfl|h
      · exact .inl rfl
      · have := (rough_prime h).mp hr
        exact .inr ⟨⟨hl,h⟩,fun k => by omega⟩
    · rintro (rfl|⟨⟨hl,h⟩,hh⟩)
      · exact ⟨le_rfl,hp,fun q hq hd => (hq.ne_one (Nat.eq_one_of_dvd_one hd)).elim⟩
      · exact ⟨h.pos,hl,(rough_prime h).mpr (by by_contra! a; exact hh ⟨by omega,h⟩)⟩
  unfold Φ
  rw [e,sum_insert (by simp [primes,Nat.not_prime_one])]
  congr 1
  unfold P
  rcases le_total (b-1) x with h|h
  · have sub : primes (b-1) ⊆ primes x :=
      fun i hi => mp'.mpr ⟨(mp'.mp hi).1.trans h,(mp'.mp hi).2⟩
    exact Nat.eq_sub_of_add_eq (sum_sdiff sub)
  · have sub : primes x ⊆ primes (b-1) :=
      fun i hi => mp'.mpr ⟨(mp'.mp hi).1.trans h,(mp'.mp hi).2⟩
    rw [sdiff_eq_empty_iff_subset.mpr sub,sum_empty,Nat.sub_eq_zero_of_le
      (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => Nat.zero_le _)]

lemma split_phi {q r : ℕ} (x : ℕ) (hlt : q < r)
    (hg : ∀ t : ℕ, t.Prime → q<t → r ≤ t) :
    Φ x q = Φ x r + (if q.Prime then q * Φ (x/q) q else 0) := by
  have sub : R x r ⊆ R x q := by
    intro n hn
    obtain ⟨a,b,c⟩ := mr.mp hn
    exact mr.mpr ⟨a,b,fun t ht hd => hlt.le.trans (c t ht hd)⟩
  have diff (n : ℕ) : n ∈ R x q \ R x r ↔ n ∈ R x q ∧ q.Prime ∧ q ∣ n := by
    rw [mem_sdiff]
    constructor
    · rintro ⟨h,hh⟩
      refine ⟨h,?_⟩
      by_contra k
      obtain ⟨a,b,c⟩ := mr.mp h
      refine hh (mr.mpr ⟨a,b,?_⟩)
      intro t ht hd
      rcases (c t ht hd).eq_or_lt with e|lt
      · exact (k (e.symm ▸ And.intro ht hd)).elim
      · exact hg t ht lt
    · rintro ⟨h,hq,hd⟩
      exact ⟨h,fun t => not_le.mpr hlt ((mr.mp t).2.2 q hq hd)⟩
  unfold Φ
  conv => lhs; rw [← sum_sdiff sub,add_comm]
  congr 1
  split
  next hq =>
    rw [mul_sum]
    symm
    apply sum_bij (fun m _ => m*q)
    · intro m hm
      obtain ⟨a,b,c⟩ := mr.mp hm
      rw [diff]
      refine ⟨mr.mpr ⟨Nat.mul_pos a hq.pos,(Nat.le_div_iff_mul_le hq.pos).mp b,?_⟩,hq,dvd_mul_left _ _⟩
      intro t ht hd
      rcases ht.dvd_mul.mp hd with h|h
      · exact c t ht h
      · exact (((Nat.prime_def.mp hq).2 _ h).resolve_left ht.ne_one).ge
    · intro m hm n hn he
      exact Nat.eq_of_mul_eq_mul_right hq.pos he
    · intro n hn
      obtain ⟨h,_,hd⟩ := (diff n).mp hn
      obtain ⟨a,b,c⟩ := mr.mp h
      obtain ⟨m,rfl⟩ := hd
      exact ⟨m,mr.mpr ⟨Nat.pos_of_mul_pos_left a,(Nat.le_div_iff_mul_le hq.pos).mpr
        (by rwa [mul_comm]),fun t ht e => c _ ht (e.trans (dvd_mul_left _ _))⟩,mul_comm _ _⟩
    · exact fun _ _ => mul_comm _ _
  next hn =>
    have : R x q \ R x r = ∅ := by ext n; simp [diff,hn]
    simp [this]

lemma rec_phi (x i j : ℕ) (hj : j ≤ 1095) (hi : i ≤ j) :
    Φ x (p i) = Φ x (p j) + ∑ k ∈ Ico i j, p k * Φ (x/p k) (p k) := by
  induction j, hi using Nat.le_induction with
  | base => simp
  | succ j h ih =>
    obtain ⟨hp,hlt,_,hg⟩ := gap (i:=j) (by omega)
    rw [ih (by omega), split_phi x hlt hg, if_pos hp, sum_Ico_succ_top h]
    ac_rfl

def tri (x : ℕ) := Nat.div (Nat.mul x (Nat.add x 1)) 2
lemma phi2 (x : ℕ) : Φ x (p 0) = tri x := by
  rw [p0]
  have e : R x 2 = range (x+1) \ {0} := by
    ext n
    rw [mr,mem_sdiff,mem_range,mem_singleton]
    have : Rough 2 n := fun q hq _ => hq.two_le
    simp only [this, and_true]
    omega
  unfold Φ
  have h : ({0} : Finset ℕ) ⊆ range (x+1) := by simp
  have hx := sum_sdiff (f:=fun i : ℕ => i) h
  rw [sum_singleton,add_zero] at hx
  rw [e,hx]
  change _ = x*(x+1)/2
  have := sum_range_id_mul_two (x+1)
  rw [Nat.add_sub_cancel,mul_comm (x+1)] at this
  omega

lemma first_as (s x : ℕ) (t : Finset ℕ)
    (ht : ∀ i, i < (x+1)/2 → ((s.testBit i = true) ↔ 2*i+1 ∈ t))
    (ho : ∀ n ∈ t, n % 2 = 1 ∧ n ≤ x) :
    first s ((x+1)/2) = ∑ n ∈ t, n := by
  rw [first_eq]
  simp only [value,bitv,mul_ite,mul_one,mul_zero,← sum_filter]
  apply sum_bij (fun i _ => 2*i+1)
  · intro i hi
    obtain ⟨hl,hb⟩ := mem_filter.mp hi
    exact (ht i (mem_range.mp hl)).mp hb
  · intros i _ j _ h
    omega
  · intro n hn
    obtain ⟨hn1,hn2⟩ := ho n hn
    have e : n/2 < (x+1)/2 := by omega
    have en : 2*(n/2)+1 = n := by omega
    exact ⟨n/2,mem_filter.mpr ⟨mem_range.mpr e,(ht _ e).mpr (en.symm ▸ hn)⟩,en⟩
  · intros; rfl

lemma first_phi {x L a : ℕ} (ha : a ≤ 1095) (ha' : 0 < a) (hl : x ≤ 2*L) :
    first (sieve false L a) ((x+1)/2) = Φ x (p a) := by
  apply first_as
  · intro i hi
    rw [bit_sieve ha (by omega),mr]
    simp only [Bool.false_eq_true,false_and,or_false]
    exact ⟨fun h => ⟨by omega,by omega,h⟩,fun h => h.2.2⟩
  · intro n hn
    obtain ⟨_,h,r⟩ := mr.mp hn
    have hne : ¬ 2 ∣ n := fun h2 => not_le.mpr (pm ha' ha) (p0.symm ▸ r 2 Nat.prime_two h2)
    exact ⟨by omega,h⟩

lemma first_P {x L a : ℕ} (ha : a ≤ 1095) (hp : 2 ≤ x) (hl : x ≤ 2*L)
    (hs : x < p a * p a) :
    1 + first (sieve true L a) ((x+1)/2) = P x := by
  have e : first (sieve true L a) ((x+1)/2) = ∑ n ∈ insert 1 (primes x \ {2}), n := by
    apply first_as
    · intro i hi
      rw [bit_sieve ha (by omega),mem_insert,mem_sdiff,mp',mem_singleton]
      simp only [true_and]
      constructor
      · rintro (h|h)
        · rcases short hs (by omega : 2*i+1 ≤ x) (by omega) h with h1 | h1
          · exact Or.inl h1
          · exact Or.inr ⟨⟨by omega,h1⟩,by omega⟩
        · exact Or.inr ⟨⟨by omega,h⟩,by omega⟩
      · rintro (h|⟨⟨_,h⟩,_⟩)
        · rw [h]
          left
          exact fun q hq hd => (hq.ne_one (Nat.eq_one_of_dvd_one hd)).elim
        · exact Or.inr h
    · intro n hn
      rw [mem_insert,mem_sdiff,mp',mem_singleton] at hn
      rcases hn with rfl|⟨⟨hlt,hpr⟩,hne⟩
      · omega
      exact ⟨hpr.eq_two_or_odd.resolve_left hne,hlt⟩
  have h : ({2} : Finset ℕ) ⊆ primes x := singleton_subset_iff.mpr (mp'.mpr ⟨hp,Nat.prime_two⟩)
  have he := sum_sdiff (f:=fun i : ℕ => i) h
  rw [sum_singleton] at he
  rw [e,sum_insert (by simp [primes,Nat.not_prime_one])]
  unfold P
  omega
def unitVal (s i : Nat) :=
  let x := normArg (tile s) (Nat.div i 8192)
  Nat.mul (Nat.add (Nat.mul 2 i) 1) (Nat.land (Nat.shiftRight x (Nat.mod i 8192)) 1)

def fine (s n : Nat) :=
  let b := Nat.div n 64
  Nat.add (normArg (fun j => first s (Nat.mul j 64)) b)
    (normArg (fun j => scan (fun i => unitVal s (Nat.add (Nat.mul j 64) i)) (Nat.mod n 64)) b)

def sm (x : Nat) :=
  bif Nat.ble 2 x then Nat.add 1 (normArg (fine (sieve true 409600 160)) (Nat.div (Nat.add x 1) 2))
  else 0


def len (j : Nat) :=
  bif Nat.ble j 29 then 35500000 else
  bif Nat.ble j 34 then 20700000 else
  bif Nat.ble j 39 then 14700000 else
  bif Nat.ble j 63 then 11000000 else
  bif Nat.ble j 99 then 3600000 else
  bif Nat.ble j 159 then 1200000 else 409600

def leaf (t j : Nat) :=
  bif Nat.ble (Nat.add t 1) (Nat.mul (p j) (p j)) && Nat.ble t 819200 then
    Nat.add 1 (Nat.sub (sm t) (sm (Nat.sub (p j) 1))) else
    first (normArg (fun L => sieve false L j) (len j)) (Nat.div (Nat.add t 1) 2)

def row (x j : Nat) :=
  Nat.mul (p j) (scan (fun k =>
    let u := Nat.sub 1094 k
    Nat.mul (p u) (leaf (Nat.div (Nat.div x (p j)) (p u)) j)) (Nat.sub 1094 j))

def pairs (x l n : Nat) := rs (normArg (row x)) 11 l n
lemma unit_eq (s i : ℕ) : unitVal s i = value s i := by
  change (2*i+1) * ((normArg (tile s) (i/8192) >>> (i%8192)) &&& 1) = _
  rw [normArg_eq, Nat.and_one_is_mod]
  unfold value bitv
  congr 1
  have e : (tile s (i/8192) >>> (i%8192)).testBit 0 = s.testBit i := by
    rw [Nat.testBit_shiftRight,add_zero,tile_bit _ _ _ (by omega), Nat.div_add_mod]
  rw [← e,Nat.testBit_zero]
  simp only [decide_eq_true_eq]
  split <;> omega

lemma fine_eq (s n : ℕ) : fine s n = first s n := by
  change normArg (fun j => first s (j*64)) (n/64) +
    normArg (fun j => scan (fun i => unitVal s (j*64+i)) (n%64)) (n/64) = _
  simp only [normArg_eq, first_eq, scan_eq,unit_eq]
  rw [← sum_range_add,mul_comm _ 64,Nat.div_add_mod]

lemma sm_ok {x : ℕ} (h : x ≤ 819200) : sm x = P x := by
  change (bif Nat.ble 2 x then 1 + normArg (fine (sieve true 409600 160)) ((x+1)/2) else 0) = _
  simp only [cond_eq_ite, Nat.ble_eq,normArg_eq,fine_eq]
  split
  next hx =>
    exact first_P (by decide) hx (by omega) (by rw [show p 160 = 947 by decide +kernel]; omega)
  next hx =>
    have e : primes x = ∅ := by
      ext i
      rw [mp']
      simp only [notMem_empty,iff_false]
      rintro ⟨a,b⟩
      have := b.two_le
      omega
    simp [P,e]


lemma plen {j t : ℕ} (hj : 24 ≤ j) (hj' : j ≤ 1095)
    (h : t * (p j) * (p j) ≤ 667515565537) : t ≤ 2 * len j := by
  have bound (k z : ℕ) (hk : k ≤ j) (hz : p k = z) : t*z*z ≤ 667515565537 := by
    have e : z ≤ p j := by rw [← hz]; exact (hk.eq_or_lt.elim (by intro e; rw [e]) (fun l => (pm l hj').le))
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ e) e).trans h
  change t ≤ 2 * (bif Nat.ble j 29 then 35500000 else bif Nat.ble j 34 then 20700000 else
    bif Nat.ble j 39 then 14700000 else bif Nat.ble j 63 then 11000000 else
    bif Nat.ble j 99 then 3600000 else bif Nat.ble j 159 then 1200000 else 409600)
  simp only [cond_eq_ite,Nat.ble_eq]
  split
  · have := bound 24 97 hj pb; omega
  split
  · have := bound 30 127 (by omega) (by decide +kernel); omega
  split
  · have := bound 35 151 (by omega) (by decide +kernel); omega
  split
  · have := bound 40 179 (by omega) (by decide +kernel); omega
  split
  · have := bound 64 313 (by omega) (by decide +kernel); omega
  split
  · have := bound 100 547 (by omega) (by decide +kernel); omega
  · have := bound 160 947 (by omega) (by decide +kernel); omega

lemma leaf_ok {x j i : ℕ} (hx : 100000000 ≤ x) (hx' : x ≤ 667515565537)
    (hj : 24 ≤ j) (hji : j < i) (hi : i < 1095) :
    leaf (x / p j / p i) j = Φ (x / p j / p i) (p j) := by
  let t := x / p j / p i
  have hji' := pm hji hi.le
  have hu := pm hi le_rfl
  rw [pa] at hu
  have hj' := p2 (i:=j) (by omega)
  have hp : 0 < t := by
    change 1 ≤ x / p j / p i
    rw [Nat.le_div_iff_mul_le (by omega),Nat.le_div_iff_mul_le (by omega),one_mul]
    exact (Nat.mul_le_mul hu.le (hji'.trans hu).le).trans (by omega)
  change (bif Nat.ble (t+1) (p j * p j) && Nat.ble t 819200
    then 1 + (sm t - sm (p j - 1)) else first (normArg (fun L => sieve false L j) (len j)) ((t+1)/2)) = Φ t (p j)
  simp only [cond_eq_ite,Bool.and_eq_true,Nat.ble_eq]
  split
  next h => rw [sm_ok h.2,sm_ok (by omega),short_phi h.1 hp hj']
  next =>
    rw [normArg_eq]
    apply first_phi (by omega) (by omega)
    apply plen hj (by omega)
    calc
      _ ≤ t * p i * p j := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hji'.le)
      _ ≤ x / p j * p j := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
      _ ≤ x := Nat.div_mul_le_self _ _
      _ ≤ _ := hx'

noncomputable def rowSum (x j : ℕ) := p j * ∑ i ∈ Ico (j+1) 1095, p i * Φ (x / p j / p i) (p j)

lemma rs_ico (f : ℕ → ℕ) (d l n : ℕ) (h : n ≤ 2^d) :
    rs f d l n = ∑ i ∈ Ico l (l+n), f i := by
  rw [rs_eq _ _ _ _ h,sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]

lemma row_ok {x j : ℕ} (hx : 100000000 ≤ x) (hx' : x ≤ 667515565537)
    (hj : j ∈ Ico 24 1095) : row x j = rowSum x j := by
  obtain ⟨ha,hb⟩ := mem_Ico.mp hj
  let f := fun i => p i * leaf (x / p j / p i) j
  change p j * scan (fun k => f (1094-k)) (1094-j) = _
  rw [scan_eq, ← Nat.Ico_zero_eq_range,sum_Ico_reflect f 0 (n:=1094) (by omega),
    show 1094+1-(1094-j) = j+1 by omega]
  unfold rowSum
  congr 1
  apply sum_congr rfl
  intro i hi
  obtain ⟨hl,hh⟩ := mem_Ico.mp hi
  unfold f
  rw [leaf_ok hx hx' ha hl hh]

lemma pairs_ok {x l n : ℕ} (hx : 100000000 ≤ x) (hx' : x ≤ 667515565537)
    (hl : 24 ≤ l) (hn : l+n ≤ 1095) :
    pairs x l n = ∑ i ∈ Ico l (l+n), rowSum x i := by
  rw [pairs,rs_ico _ _ _ _ (by omega)]
  apply sum_congr rfl
  intro j hj
  rw [normArg_eq,row_ok hx hx' (by simp only [mem_Ico] at *; omega)]

lemma triangle (x : ℕ) :
    Φ x (p 1095) + (∑ i ∈ Ico 24 1095, p i * Φ (x/p i) (p 24)) =
    Φ x (p 24) + (∑ j ∈ Ico 24 1095, rowSum x j) := by
  have e := rec_phi x 24 1095 le_rfl (by decide)
  rw [e]
  have h : (∑ i ∈ Ico 24 1095, p i * Φ (x/p i) (p 24)) =
      (∑ i ∈ Ico 24 1095, p i * Φ (x/p i) (p i)) + ∑ j ∈ Ico 24 1095, rowSum x j := by
    unfold rowSum
    simp only [mul_sum]
    rw [sum_Ico_Ico_comm',← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    obtain ⟨a,b⟩ := mem_Ico.mp hi
    rw [rec_phi (x/p i) 24 i b.le a,mul_add,mul_sum]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,mul_comm (p i) (p j)]
    ring
  rw [h,add_assoc]


def little (d : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun t _ => tri t)
    (fun _ recu t j =>
      bif Nat.beq j 0 then tri t else
      bif Nat.ble t 8000000 && Nat.ble 5 j then first (sieve false 4000000 j) (Nat.div (Nat.add t 1) 2)
      else Nat.sub (tri t) (scan (fun i => Nat.mul (p i) (recu (Nat.div t (p i)) i)) j)) d

lemma little_ok {d j : ℕ} (hj : j ≤ d) (hd : d ≤ 24) (t : ℕ) :
    little d t j = Φ t (p j) := by
  induction d generalizing t j with
  | zero => have : j = 0 := by omega
            subst j; rw [phi2]; rfl
  | succ d ih =>
    change (bif Nat.beq j 0 then tri t else
      bif Nat.ble t 8000000 && Nat.ble 5 j then first (sieve false 4000000 j) ((t+1)/2)
      else tri t - scan (fun i => p i * little d (t / p i) i) j) = _
    simp only [cond_eq_ite,Nat.beq_eq,Nat.ble_eq,Bool.and_eq_true]
    split
    next h => rw [h,phi2]
    next h =>
      split
      next ht => exact first_phi (by omega) (by omega) (by omega)
      next =>
        rw [scan_eq,← phi2,rec_phi t 0 j (by omega) (by omega),Nat.Ico_zero_eq_range]
        have hh := sum_congr (s₁:=range j) (s₂:=range j) rfl
          (f:=fun i => p i * little d (t / p i) i)
          (g:=fun i => p i * Φ (t/p i) (p i))
          (fun i hi => by rw [ih (by have := mem_range.mp hi; omega) (by omega)])
        rw [hh,Nat.add_sub_cancel]

def linearSlice (x l n : ℕ) :=
  rs (fun i => Nat.mul (p i) (little 24 (Nat.div x (p i)) 24)) 11 l n

lemma linear_ok (x l n : ℕ) (hn : l + n ≤ 1095) :
    linearSlice x l n = ∑ i ∈ Ico l (l + n), p i * Φ (x / p i) (p 24) := by
  rw [linearSlice, rs_ico _ _ _ _ (by omega)]
  change ∑ i ∈ Ico l (l + n), p i * little 24 (x / p i) 24 = _
  apply sum_congr rfl
  intro i _
  rw [little_ok le_rfl le_rfl]

lemma linear_combine {x l a b u v : ℕ} (hn : l + (a + b) ≤ 1095)
    (h : linearSlice x l a = u) (k : linearSlice x (l + a) b = v) :
    linearSlice x l (a + b) = u + v := by
  rw [linear_ok _ _ _ hn, ← h, ← k, linear_ok _ _ _ (by omega), linear_ok _ _ _ (by omega),
    sum_Ico_consecutive _ (by omega) (by omega), add_assoc]

lemma relation {x : ℕ} (hx : 100000000 ≤ x) (hx' : x ≤ 667515565537) :
    Φ x 8803 + linearSlice x 24 1071 = little 24 x 24 + pairs x 24 1071 := by
  rw [← pa, little_ok le_rfl le_rfl, pairs_ok hx hx' le_rfl le_rfl, linear_ok _ _ _ le_rfl]
  exact triangle x

lemma pairs_split {x l a b : ℕ} (hx : 100000000 ≤ x) (hx' : x ≤ 667515565537)
    (hl : 24 ≤ l) (hn : l+(a+b) ≤ 1095) :
    pairs x l (a+b) = pairs x l a + pairs x (l+a) b := by
  rw [pairs_ok hx hx' hl hn, pairs_ok hx hx' hl (by omega),
    pairs_ok hx hx' (by omega) (by omega),sum_Ico_consecutive _ (by omega) (by omega),add_assoc]

lemma Pmono : Monotone P := by
  intro x y h
  apply sum_le_sum_of_subset_of_nonneg
  · intro n hn
    exact mp'.mpr ⟨(mp'.mp hn).1.trans h,(mp'.mp hn).2⟩
  · intros; omega

lemma Psucc (n : ℕ) : P (n+1) = P n + (if (n+1).Prime then n+1 else 0) := by
  unfold P primes
  rw [sum_filter,sum_filter,sum_range_succ]

def cost (x q : ℕ) : ℕ := if q.Prime then q*(P (x/q) - P (q-1)) else 0

lemma semiAux {x : ℕ} (hx : 100000000 ≤ x) (hx' : x ≤ 667515565537)
    {n : ℕ} (hn : 8802 ≤ n) (hu : n ≤ 819199) :
    Φ x 8803 + P 8802 = Φ x (n+1) + P n + ∑ q ∈ Ico 8803 (n+1), cost x q := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    have hs : x/(n+1) < (n+1)*(n+1) := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      exact lt_of_lt_of_le (show x < 8803*8803*8803 by omega)
        (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega))
    have hp : 0 < x/(n+1) := Nat.div_pos (by omega) (by omega)
    rw [ih (by omega),split_phi x (Nat.lt_succ_self (n+1)) (fun _ _ e => e),Psucc,
      sum_Ico_succ_top (show 8803 ≤ n+1 by omega),short_phi hs hp (by omega)]
    unfold cost
    rw [Nat.add_sub_cancel]
    split <;> ring

lemma semiMath {x : ℕ} (hx : 100000000 ≤ x) (hx' : x ≤ 667515565537) :
    Φ x 8803 + P 8802 = 1 + P x + ∑ q ∈ Ico 8803 819200, cost x q := by
  have h := semiAux hx hx' (n:=819199) (by decide) le_rfl
  rw [short_phi (by omega : x < (819199+1)*(819199+1)) (by omega) (by decide),
    Nat.add_sub_cancel,add_assoc 1, Nat.sub_add_cancel (Pmono (by omega : 819199 ≤ x))] at h
  exact h

lemma oddCosts (x : ℕ) :
    (∑ q ∈ Ico 8803 819200, cost x q) =
    ∑ i ∈ range 409600, if i ≤ 4400 then 0 else cost x (2*i+1) := by
  have e (q : ℕ) (hq : 8803 ≤ q) (he : q % 2 ≠ 1) : cost x q = 0 := by
    have h : ¬ q.Prime := fun k => by have := k.eq_two_or_odd; omega
    simp [cost,h]
  rw [← sum_filter_of_ne (p:=fun q => q%2 = 1) (by
    intro q hq h
    by_contra hh
    exact h (e q (mem_Ico.mp hq).1 hh))]
  rw [show (fun i => if i ≤ 4400 then 0 else cost x (2*i+1)) =
      (fun i => if ¬ i ≤ 4400 then cost x (2*i+1) else 0) by funext i; rw [ite_not],
    ← sum_filter]
  symm
  apply sum_bij (fun i _ => 2*i+1)
  · intro i hi
    simp only [mem_filter,mem_range,mem_Ico] at *
    omega
  · intros i _ j _ h; omega
  · intro q hq
    simp only [mem_filter,mem_Ico] at hq
    refine ⟨q/2,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩,?_⟩
    omega
  · intros; rfl

lemma oddVal {i : ℕ} (hi : i < 409600) (hi' : 4400 < i) :
    unitVal (sieve true 409600 160) i = if (2*i+1).Prime then 2*i+1 else 0 := by
  rw [unit_eq]
  have h : (sieve true 409600 160).testBit i = true ↔ (2*i+1).Prime := by
    rw [bit_sieve (by decide) hi]
    simp only [true_and,or_iff_right_iff_imp]
    intro r
    exact (short (by rw [show p 160 = 947 by decide +kernel]; omega :
      2*i+1 < p 160 * p 160) le_rfl (by omega) r).resolve_left (by omega)
  simp [value,bitv,h]



def segStart (keep : Bool) (off d : ℕ) : ℕ :=
  let s0 := Nat.add (Nat.div d 2) (bif keep then d else 0)
  bif Nat.ble off s0 then Nat.sub s0 off
  else
    let r := Nat.mod (Nat.sub off s0) d
    bif Nat.beq r 0 then 0 else Nat.sub d r

def segMultiples (keep : Bool) (off L d : ℕ) : ℕ :=
  Nat.shiftLeft (rep d (Nat.add (Nat.div L d) 1)) (segStart keep off d)

def segStrikes (keep : Bool) (off L a : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun j prev =>
    bif Nat.beq j 0 then 0 else Nat.lor prev (segMultiples keep off L (p j))) a

def segSieve (keep : Bool) (off L a : ℕ) : ℕ :=
  Nat.xor (segStrikes keep off L a) (ones L)

lemma segStart_iff {d i off : ℕ} (hd : 0 < d) (keep : Bool) :
    (segStart keep off d ≤ i ∧ d ∣ i - segStart keep off d) ↔
    (d / 2 + (bif keep then d else 0) ≤ off + i ∧ d ∣ off + i - (d / 2 + (bif keep then d else 0))) := by
  set s0 := d / 2 + (bif keep then d else 0)
  change ((bif Nat.ble off s0 then s0 - off else
    let r := (off - s0) % d; bif Nat.beq r 0 then 0 else d - r) ≤ i ∧
    d ∣ i - (bif Nat.ble off s0 then s0 - off else
      let r := (off - s0) % d; bif Nat.beq r 0 then 0 else d - r)) ↔ _
  simp only [cond_eq_ite, Nat.ble_eq, Nat.beq_eq]
  split
  next h =>
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, by rwa [show off + i - s0 = i - (s0 - off) by omega]⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, by rwa [show i - (s0 - off) = off + i - s0 by omega]⟩
  next h =>
    have hlt : (off - s0) % d < d := Nat.mod_lt _ hd
    have hdiv : off + i - s0 = d * ((off - s0) / d) + ((off - s0) % d + i) := by
      have := Nat.div_add_mod (off - s0) d
      omega
    have hdvd_iff : d ∣ off + i - s0 ↔ d ∣ (off - s0) % d + i := by
      rw [hdiv, Nat.dvd_add_right (dvd_mul_right d _)]
    split
    next hr =>
      rw [hr, zero_add] at hdvd_iff
      simp only [Nat.zero_le, Nat.sub_zero, true_and, show s0 ≤ off + i by omega]
      exact hdvd_iff.symm
    next hr =>
      rw [hdvd_iff]
      simp only [show s0 ≤ off + i by omega, true_and]
      constructor
      · rintro ⟨h1, h2⟩
        rw [show (off - s0) % d + i = d + (i - (d - (off - s0) % d)) by omega]
        exact dvd_add dvd_rfl h2
      · intro h2
        have h1 : d - (off - s0) % d ≤ i := by
          by_contra hc
          have hpos : 0 < (off - s0) % d + i := by omega
          have := Nat.le_of_dvd hpos h2
          omega
        refine ⟨h1, ?_⟩
        rw [show (off - s0) % d + i = d + (i - (d - (off - s0) % d)) by omega] at h2
        exact (Nat.dvd_add_right dvd_rfl).mp h2

lemma bit_segMult {d i off L : ℕ} (hp : d.Prime) (h2 : 2 < d) (hi : i < L) (keep : Bool) :
    (segMultiples keep off L d).testBit i = true ↔
      d ∣ 2 * (off + i) + 1 ∧ (keep = true → 2 * (off + i) + 1 ≠ d) := by
  have ho : 2 * (d / 2) + 1 = d := by have := hp.eq_two_or_odd; omega
  have hl : L < d * (L / d + 1) := by
    rw [Nat.mul_succ]
    have := Nat.mod_add_div L d
    have := Nat.mod_lt L hp.pos
    omega
  have hd : d ∣ 2 * (off + i) + 1 ↔ d / 2 ≤ off + i ∧ d ∣ off + i - d / 2 := by
    constructor
    · intro e
      have hh := Nat.le_of_dvd (show 0 < 2 * (off + i) + 1 by omega) e
      have h : d ∣ 2 * (off + i - d / 2) := by
        rw [show 2 * (off + i - d / 2) = 2 * (off + i) + 1 - d by omega]
        exact Nat.dvd_sub e dvd_rfl
      refine ⟨by omega, (hp.dvd_mul.mp h).resolve_left fun k => ?_⟩
      exact not_le.mpr h2 (Nat.le_of_dvd (by decide) k)
    · rintro ⟨h, k⟩
      rw [show 2 * (off + i) + 1 = 2 * (off + i - d / 2) + d by omega]
      exact dvd_add (dvd_mul_of_dvd_right k _) dvd_rfl
  change ((rep d (L / d + 1) <<< segStart keep off d).testBit i = true) ↔ _
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    bit_rep hp.pos (by omega), segStart_iff hp.pos keep, hd]
  cases keep
  · simp
  · simp only [forall_const, cond_true]
    constructor
    · rintro ⟨ha, hb⟩
      rw [show off + i - (d / 2 + d) = off + i - d / 2 - d by omega] at hb
      exact ⟨⟨by omega, by
        rw [← Nat.sub_add_cancel (show d ≤ off + i - d / 2 by omega)]
        exact dvd_add hb dvd_rfl⟩, by omega⟩
    · rintro ⟨⟨ha, hb⟩, hc⟩
      have := Nat.le_of_dvd (show 0 < off + i - d / 2 by omega) hb
      exact ⟨by omega, by
        rw [show off + i - (d / 2 + d) = off + i - d / 2 - d by omega]
        exact Nat.dvd_sub hb dvd_rfl⟩

lemma bit_segStrikes {a off L i : ℕ} (ha : a ≤ 1095) (hi : i < L) (keep : Bool) :
    (segStrikes keep off L a).testBit i = true ↔
    ∃ j < a, p j ∣ 2 * (off + i) + 1 ∧ (keep = true → 2 * (off + i) + 1 ≠ p j) := by
  induction a with
  | zero => simp [segStrikes]
  | succ a ih =>
    change ((bif Nat.beq a 0 then 0 else segStrikes keep off L a ||| segMultiples keep off L (p a)).testBit i = true) ↔ _
    by_cases h : a = 0
    · subst a
      simp [p0, show ¬ 2 ∣ 2 * (off + i) + 1 by omega]
    simp only [cond_eq_ite, Nat.beq_eq, if_neg h, Nat.testBit_or, Bool.or_eq_true,
      ih (by omega), bit_segMult (gap (i := a) (by omega)).1 (by rw [← p0]; exact pm (by omega) (by omega)) hi,
      Nat.exists_lt_succ_right]

lemma bit_segSieve {a off L i : ℕ} (ha : a ≤ 1095) (hi : i < L) (keep : Bool) :
    (segSieve keep off L a).testBit i = true ↔
    Rough (p a) (2 * (off + i) + 1) ∨ (keep = true ∧ (2 * (off + i) + 1).Prime) := by
  change ((segStrikes keep off L a ^^^ (1 <<< L) - 1).testBit i = true) ↔ _
  rw [Nat.testBit_xor, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true hi]
  have h := bit_segStrikes (off := off) ha hi keep
  let n := 2 * (off + i) + 1
  have e : ¬ (segStrikes keep off L a).testBit i = true ↔
      Rough (p a) n ∨ (keep = true ∧ n.Prime) := by
    rw [h]
    constructor
    · intro h'
      by_cases hh : keep = true ∧ n.Prime
      · exact Or.inr hh
      left
      intro q hq hd
      by_contra! lt
      obtain ⟨j, hj, rfl⟩ := (cover ha hq).mp lt
      exact h' ⟨j, hj, hd, fun hk en => hh ⟨hk, by change Nat.Prime (2 * (off + i) + 1); rwa [en]⟩⟩
    · rintro (hr | ⟨hk, hn⟩) ⟨j, hj, hd, he⟩
      · exact not_lt.mpr (hr _ (gap (i := j) (by omega)).1 hd) (pm hj ha)
      · exact he hk (((Nat.prime_def.mp hn).2 _ hd).resolve_left
          (by have := p2 (i := j) (by omega); omega)).symm
  rw [← e]
  cases (segStrikes keep off L a).testBit i <;> simp

def segPiece (off s k r : ℕ) :=
  tot (Nat.add (Nat.mul 2 (Nat.add off (Nat.mul 8192 k))) 1) (Nat.land (normArg (tile s) k) (ones r))

def segFirst (off s n : ℕ) :=
  Nat.add (scans (fun i => segPiece off s i 8192) (Nat.div n 8192))
    (segPiece off s (Nat.div n 8192) (Nat.mod n 8192))

lemma segPiece_eq (off s k r : ℕ) (hr : r ≤ 8192) :
    segPiece off s k r = ∑ i ∈ range r, (2 * (off + (8192 * k + i)) + 1) * bitv s (8192 * k + i) := by
  change tot (2 * (off + 8192 * k) + 1) (normArg (tile s) k &&& (1 <<< r) - 1) = _
  rw [normArg_eq, Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod, tot_ok _ _
    ((Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le (Nat.pow_le_pow_right (by decide) hr))]
  symm
  refine sum_subset_zero_on_sdiff (range_mono hr) ?_ ?_
  · intro i hi
    simp only [mem_sdiff, mem_range] at hi
    simp [bitv, Nat.testBit_mod_two_pow, hi.2]
  · intro i hi
    have hi' := mem_range.mp hi
    simp only [bitv, Nat.testBit_mod_two_pow, decide_eq_true hi', Bool.true_and,
      tile_bit _ _ _ (lt_of_lt_of_le hi' hr),
      show 2 * (off + (8192 * k + i)) + 1 = 2 * (off + 8192 * k) + 1 + 2 * i by ring]

lemma segFirst_eq (off s n : ℕ) :
    segFirst off s n = ∑ i ∈ range n, (2 * (off + i) + 1) * bitv s i := by
  change scans (fun i => segPiece off s i 8192) (n / 8192) + segPiece off s (n / 8192) (n % 8192) = _
  rw [scans_eq, segPiece_eq _ _ _ _ (by omega)]
  simp_rw [fun k => segPiece_eq off s k 8192 le_rfl]
  rw [← chunks (fun j => (2 * (off + j) + 1) * bitv s j), ← sum_range_add, Nat.div_add_mod]

lemma segFirst_P_zero {x L a : ℕ} (ha : a ≤ 1095) (hp : 2 ≤ x) (hl : (x + 1) / 2 ≤ L)
    (hs : x < p a * p a) :
    1 + segFirst 0 (segSieve true 0 L a) ((x + 1) / 2) = P x := by
  have h : segFirst 0 (segSieve true 0 L a) ((x + 1) / 2) =
      ∑ n ∈ insert 1 (primes x \ {2}), n := by
    rw [segFirst_eq]
    simp only [zero_add, bitv, mul_ite, mul_one, mul_zero, ← sum_filter]
    apply sum_bij (fun i _ => 2 * i + 1)
    · intro i hi
      obtain ⟨h1, h2⟩ := mem_filter.mp hi
      have h1' := mem_range.mp h1
      rw [bit_segSieve ha (by omega)] at h2
      simp only [zero_add, true_and] at h2
      rw [mem_insert, mem_sdiff, mp', mem_singleton]
      rcases h2 with h2 | h2
      · rcases short hs (by omega : 2 * i + 1 ≤ x) (by omega) h2 with h1 | hpr
        · exact Or.inl h1
        · exact Or.inr ⟨⟨by omega, hpr⟩, by omega⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, by omega⟩
    · intro i _ j _ he; omega
    · intro n hn
      rw [mem_insert, mem_sdiff, mp', mem_singleton] at hn
      rcases hn with rfl | ⟨⟨hlt, hpr⟩, hne⟩
      · refine ⟨0, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, by omega⟩
        rw [bit_segSieve ha (by omega)]
        left
        intro q hq hd
        exact (hq.ne_one (Nat.eq_one_of_dvd_one hd)).elim
      · have ho : n % 2 = 1 := hpr.eq_two_or_odd.resolve_left hne
        refine ⟨n / 2, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, by omega⟩
        rw [bit_segSieve ha (by omega)]
        right
        exact ⟨rfl, by rwa [show 2 * (0 + n / 2) + 1 = n by omega]⟩
    · intros; rfl
  have h2sub : ({2} : Finset ℕ) ⊆ primes x := singleton_subset_iff.mpr (mp'.mpr ⟨hp, Nat.prime_two⟩)
  have he := sum_sdiff (f := fun i : ℕ => i) h2sub
  rw [sum_singleton] at he
  rw [h, sum_insert (by simp [primes, Nat.not_prime_one])]
  unfold P
  omega

lemma segFirst_P_pos {off L a n : ℕ} (hoff : 2 ≤ off) (ha : a ≤ 1095)
    (hn : n ≤ L) (hs : 2 * (off + n) ≤ p a * p a) :
    P (2 * off - 1) + segFirst off (segSieve true off L a) n = P (2 * (off + n) - 1) := by
  have hsub : primes (2 * off - 1) ⊆ primes (2 * (off + n) - 1) :=
    fun q hq => mp'.mpr ⟨by have := (mp'.mp hq).1; omega, (mp'.mp hq).2⟩
  have hdiff : segFirst off (segSieve true off L a) n =
      ∑ q ∈ primes (2 * (off + n) - 1) \ primes (2 * off - 1), q := by
    rw [segFirst_eq]
    simp only [bitv, mul_ite, mul_one, mul_zero, ← sum_filter]
    apply sum_bij (fun i _ => 2 * (off + i) + 1)
    · intro i hi
      obtain ⟨h1, h2⟩ := mem_filter.mp hi
      have h1' := mem_range.mp h1
      rw [bit_segSieve ha (by omega)] at h2
      have hpr : (2 * (off + i) + 1).Prime := by
        rcases h2 with h2 | ⟨_, h2⟩
        · exact (short (by omega : 2 * (off + i) + 1 < p a * p a) le_rfl (by omega) h2).resolve_left (by omega)
        · exact h2
      rw [mem_sdiff, mp', mp']
      exact ⟨⟨by omega, hpr⟩, fun k => by omega⟩
    · intro i _ j _ he; omega
    · intro q hq
      rw [mem_sdiff, mp', mp'] at hq
      obtain ⟨⟨hq1, hpr⟩, hq2⟩ := hq
      have hgt : 2 * off ≤ q := by by_contra! h; exact hq2 ⟨by omega, hpr⟩
      have ho : q % 2 = 1 := hpr.eq_two_or_odd.resolve_left (by omega)
      refine ⟨q / 2 - off, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, by omega⟩
      rw [bit_segSieve ha (by omega)]
      right
      exact ⟨rfl, by rwa [show 2 * (off + (q / 2 - off)) + 1 = q by omega]⟩
    · intros; rfl
  rw [hdiff, add_comm]
  exact sum_sdiff hsub

lemma segP_zero_step {x L a val nxt : ℕ} (ha : a ≤ 1095) (hp : 2 ≤ x)
    (hl : (x + 1) / 2 ≤ L) (hs : x < p a * p a) (hn : (x + 1) / 2 = L) (hnxt : 1 + val = nxt)
    (hv : segFirst 0 (segSieve true 0 L a) L = val) :
    P x = nxt := by
  subst hnxt
  have h := segFirst_P_zero ha hp hl hs
  rw [hn, hv] at h
  exact h.symm

lemma segP_step {off L a n lo hi prev val nxt : ℕ}
    (hoff : 2 ≤ off) (ha : a ≤ 1095) (hn : n ≤ L) (hs : 2 * (off + n) ≤ p a * p a)
    (hlo : 2 * off - 1 = lo) (hhi : 2 * (off + n) - 1 = hi) (hnxt : prev + val = nxt)
    (hp : P lo = prev) (hv : segFirst off (segSieve true off L a) n = val) :
    P hi = nxt := by
  subst hlo hhi hnxt
  rw [← hp, ← hv]
  exact (segFirst_P_pos hoff ha hn hs).symm

lemma P_of_half {x : ℕ} (hx : 4 ≤ x) : P (2 * ((x + 1) / 2) - 1) = P x := by
  by_cases ho : x % 2 = 1
  · congr 1; omega
  · have he : 2 * ((x + 1) / 2) - 1 = x - 1 := by omega
    rw [he]
    have hnp : ¬ x.Prime := fun hp => by have := hp.eq_two_or_odd; omega
    have e := Psucc (x - 1)
    rw [show x - 1 + 1 = x by omega, if_neg hnp, add_zero] at e
    exact e.symm

def segCoin (x off L a base i : Nat) : Nat :=
  let q := unitVal (sieve true 409600 160) i
  bif Nat.beq q 0 then 0 else
  let n := Nat.div (Nat.add (Nat.div x q) 1) 2
  Nat.mul q (Nat.sub (Nat.add base (segFirst off (segSieve true off L a) (Nat.sub n off))) (sm (Nat.sub q 1)))

def segSemi (x off L a base lo len : Nat) : Nat :=
  rs (fun i => segCoin x off L a base i) 19 lo len

lemma segSemi_ok {x off L a base lo len hi val : ℕ}
    (hlo : 4401 ≤ lo) (hhi_eq : lo + len = hi) (hhi : hi ≤ 409600)
    (ha : a ≤ 1095)
    (hbase : (off = 0 ∧ base = 1) ∨ (2 ≤ off ∧ ∃ plo, 2 * off - 1 = plo ∧ P plo = base))
    (hlow : off ≤ (x / (2 * (hi - 1) + 1) + 1) / 2)
    (hup : (x / (2 * lo + 1) + 1) / 2 ≤ off + L)
    (hsq : x / (2 * lo + 1) < p a * p a)
    (hmin : 4 ≤ x / (2 * (hi - 1) + 1))
    (hv : segSemi x off L a base lo len = val) :
    ∑ i ∈ Ico lo hi, cost x (2 * i + 1) = val := by
  subst hhi_eq
  rw [← hv, segSemi, rs_ico _ _ _ _ (by omega)]
  symm
  apply sum_congr rfl
  intro i hi'
  obtain ⟨hi1, hi2⟩ := mem_Ico.mp hi'
  have hq : unitVal (sieve true 409600 160) i = if (2 * i + 1).Prime then 2 * i + 1 else 0 :=
    oddVal (by omega) (by omega)
  change (bif Nat.beq (unitVal (sieve true 409600 160) i) 0 then 0 else
    unitVal (sieve true 409600 160) i *
      ((base + segFirst off (segSieve true off L a) ((x / unitVal (sieve true 409600 160) i + 1) / 2 - off)) -
        sm (unitVal (sieve true 409600 160) i - 1))) = cost x (2 * i + 1)
  rw [hq]
  unfold cost
  by_cases hp : (2 * i + 1).Prime
  · rw [if_pos hp, if_pos hp]
    simp only [cond_eq_ite, Nat.beq_eq, show ¬ (2 * i + 1 = 0) by omega, if_false]
    rw [sm_ok (by omega)]
    have hdiv_lo : x / (2 * (lo + len - 1) + 1) ≤ x / (2 * i + 1) :=
      Nat.div_le_div_left (by omega) (by omega)
    have hdiv_hi : x / (2 * i + 1) ≤ x / (2 * lo + 1) :=
      Nat.div_le_div_left (by omega) (by omega)
    have hn_lo : off ≤ (x / (2 * i + 1) + 1) / 2 := hlow.trans (Nat.div_le_div_right (by omega))
    have hn_hi : (x / (2 * i + 1) + 1) / 2 ≤ off + L := (Nat.div_le_div_right (by omega)).trans hup
    have hP : base + segFirst off (segSieve true off L a) ((x / (2 * i + 1) + 1) / 2 - off) =
        P (x / (2 * i + 1)) := by
      rcases hbase with ⟨rfl, rfl⟩ | ⟨hoff, plo, hplo, hPbase⟩
      · rw [Nat.sub_zero]
        exact segFirst_P_zero ha (by omega) (by omega) (by omega)
      · subst hplo hPbase
        have h1 := segFirst_P_pos (L := L) hoff ha (n := (x / (2 * i + 1) + 1) / 2 - off) (by omega) (by omega)
        rw [Nat.add_sub_cancel' hn_lo] at h1
        exact h1.trans (P_of_half (by omega))
    rw [hP]
  · rw [if_neg hp, if_neg hp]
    simp

lemma cost_tail_zero {x lo hi : ℕ} (h : x < (2 * lo + 1) * (2 * lo + 1)) :
    ∑ i ∈ Ico lo hi, cost x (2 * i + 1) = 0 := by
  apply sum_eq_zero
  intro i hi'
  have h1 : lo ≤ i := (mem_Ico.mp hi').1
  have hle : x / (2 * i + 1) ≤ 2 * i := by
    have hsq : x < (2 * i + 1) * (2 * i + 1) :=
      lt_of_lt_of_le h (Nat.mul_le_mul (by omega) (by omega))
    have := (Nat.div_lt_iff_lt_mul (show 0 < 2 * i + 1 by omega)).mpr hsq
    omega
  unfold cost
  split
  · rw [Nat.sub_eq_zero_of_le (Pmono (by omega)), mul_zero]
  · rfl

lemma semiMath' {x : ℕ} (hx : 100000000 ≤ x) (hx' : x ≤ 667515565537) :
    Φ x 8803 + P 8802 = 1 + P x + ∑ i ∈ Ico 4401 409600, cost x (2 * i + 1) := by
  rw [semiMath hx hx', oddCosts]
  apply congrArg (fun z => 1 + P x + z)
  rw [← Nat.Ico_zero_eq_range]
  have hsplit := (sum_Ico_consecutive (fun i => if i ≤ 4400 then 0 else cost x (2 * i + 1))
    (show 0 ≤ 4401 by omega) (show 4401 ≤ 409600 by omega)).symm
  rw [hsplit]
  have h0 : (∑ i ∈ Ico 0 4401, if i ≤ 4400 then 0 else cost x (2 * i + 1)) = 0 :=
    sum_eq_zero fun i hi => by simp only [mem_Ico] at hi; rw [if_pos (by omega)]
  rw [h0, zero_add]
  apply sum_congr rfl
  intro i hi
  simp only [mem_Ico] at hi
  rw [if_neg (by omega)]

lemma sum_ico_combine {f : ℕ → ℕ} {a b c u v w : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hsum : u + v = w)
    (h1 : ∑ i ∈ Ico a b, f i = u) (h2 : ∑ i ∈ Ico b c, f i = v) :
    ∑ i ∈ Ico a c, f i = w := by
  rw [← hsum, ← sum_Ico_consecutive _ hab hbc, h1, h2]


lemma prefix_eq (x : ℕ) : S (Nat.count Nat.Prime (x+1)) = P x := by
  apply sum_bij (fun i _ => Nat.nth Nat.Prime i)
  · intro i hi
    exact mp'.mpr ⟨Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count (mem_range.mp hi)),Nat.prime_nth_prime _⟩
  · intro i _ j _ h
    exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective h
  · intro q hq
    obtain ⟨h,hp⟩ := mp'.mp hq
    exact ⟨Nat.count Nat.Prime q,mem_range.mpr (Nat.count_strict_mono hp (by omega)),Nat.nth_count hp⟩
  · intros; rfl

lemma refute (h₁ : P 468872968241 = 4169395490114624428834)
    (h₂ : P 667515565537 = 8338790980229248857668) :
    ¬ (∀ n : ℕ, a n = 0 ↔ n ∈ ({0, 2, 532} : Finset ℕ)) := by
  let n := Nat.count Nat.Prime (468872968241+1)
  let k := Nat.count Nat.Prime (667515565537+1)
  have h : n ≤ k := Nat.count_monotone Nat.Prime (by decide : 468872968241+1 ≤ 667515565537+1)
  have hn : S n = 4169395490114624428834 := (prefix_eq _).trans h₁
  have hk : S k = 8338790980229248857668 := (prefix_eq _).trans h₂
  have hbig : 532 < n := by
    have hb : S n ≤ ∑ _i ∈ range n, 468872968241 := by
      apply sum_le_sum
      intro i hi
      exact Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count (mem_range.mp hi))
    rw [sum_const,card_range,smul_eq_mul] at hb
    omega
  have join : S n + F n (k-n) = S k := by
    have e : S (n+(k-n)) = S n + F n (k-n) := sum_range_add (Nat.nth Nat.Prime) n (k-n)
    rwa [Nat.add_sub_of_le h,eq_comm] at e
  have hz : a n = 0 := by
    refine Nat.eq_zero_of_le_zero (Nat.sInf_le (s:={d : ℕ | ∃ m : ℕ, F n m + d = S n}) ?_)
    exact ⟨k-n,by omega⟩
  intro e
  have := (e n).mp hz
  simp only [mem_insert,mem_singleton] at this
  omega


private def baseCheck : sm 8802 = 4478234 := by decide +kernel
lemma baseValue : P 8802 = 4478234 := (sm_ok (by decide)).symm.trans baseCheck

lemma certify (x u v w z t : ℕ) (hx : 100000000 ≤ x) (hx' : x ≤ 667515565537)
    (hc : little 24 x 24 = u) (hd : linearSlice x 24 1071 = v) (he : pairs x 24 1071 = w)
    (hf : ∑ i ∈ Ico 4401 409600, cost x (2 * i + 1) = z)
    (num : 4478234 + u + w = 1 + t + z + v) : P x = t := by
  have h := relation hx hx'
  have k := semiMath' hx hx'
  rw [hc, hd, he] at h
  rw [baseValue, hf] at k
  omega

lemma combine {x a b l u v : ℕ} (hx : 100000000 ≤ x) (hy : x ≤ 667515565537)
    (hl : 24 ≤ l) (hn : l + (a + b) ≤ 1095)
    (h : pairs x l a = u) (k : pairs x (l + a) b = v) : pairs x l (a + b) = u + v :=
  (pairs_split hx hy hl hn).trans (congrArg₂ Nat.add h k)



set_option maxHeartbeats 0 in
private def litA : little 24 468872968241 24 = 13363154617692706529168 := by decide +kernel

set_option maxHeartbeats 0 in
private def litB : little 24 667515565537 24 = 27084536033985482273118 := by decide +kernel


set_option maxHeartbeats 0 in
private def linA_0 : linearSlice 468872968241 24 54 = 3558234450725649524764 := by decide +kernel
set_option maxHeartbeats 0 in
private def linA_1 : linearSlice 468872968241 78 60 = 1411535136580783626254 := by decide +kernel
set_option maxHeartbeats 0 in
private def linA_2 : linearSlice 468872968241 138 70 = 922521465785980235914 := by decide +kernel
set_option maxHeartbeats 0 in
private def linA_3 : linearSlice 468872968241 208 130 = 1007911965760743169585 := by decide +kernel
set_option maxHeartbeats 0 in
private def linA_4 : linearSlice 468872968241 338 280 = 1144862080826804009776 := by decide +kernel
set_option maxHeartbeats 0 in
private def linA_5 : linearSlice 468872968241 618 477 = 991877689266486283506 := by decide +kernel
private lemma linA_from_4 : linearSlice 468872968241 338 757 = 2136739770093290293282 :=
  linear_combine (x := 468872968241) (l := 338) (a := 280) (b := 477) (u := 1144862080826804009776) (v := 991877689266486283506)
    (by decide) linA_4 linA_5
private lemma linA_from_3 : linearSlice 468872968241 208 887 = 3144651735854033462867 :=
  linear_combine (x := 468872968241) (l := 208) (a := 130) (b := 757) (u := 1007911965760743169585) (v := 2136739770093290293282)
    (by decide) linA_3 linA_from_4
private lemma linA_from_2 : linearSlice 468872968241 138 957 = 4067173201640013698781 :=
  linear_combine (x := 468872968241) (l := 138) (a := 70) (b := 887) (u := 922521465785980235914) (v := 3144651735854033462867)
    (by decide) linA_2 linA_from_3
private lemma linA_from_1 : linearSlice 468872968241 78 1017 = 5478708338220797325035 :=
  linear_combine (x := 468872968241) (l := 78) (a := 60) (b := 957) (u := 1411535136580783626254) (v := 4067173201640013698781)
    (by decide) linA_1 linA_from_2
private lemma linA_all : linearSlice 468872968241 24 1071 = 9036942788946446849799 :=
  linear_combine (x := 468872968241) (l := 24) (a := 54) (b := 1017) (u := 3558234450725649524764) (v := 5478708338220797325035)
    (by decide) linA_0 linA_from_1

set_option maxHeartbeats 0 in
private def linB_0 : linearSlice 667515565537 24 38 = 5968039227795414991871 := by decide +kernel
set_option maxHeartbeats 0 in
private def linB_1 : linearSlice 667515565537 62 37 = 2482031897029901603191 := by decide +kernel
set_option maxHeartbeats 0 in
private def linB_2 : linearSlice 667515565537 99 37 = 1553174085463362339804 := by decide +kernel
set_option maxHeartbeats 0 in
private def linB_3 : linearSlice 667515565537 136 40 = 1192730844869258606619 := by decide +kernel
set_option maxHeartbeats 0 in
private def linB_4 : linearSlice 667515565537 176 74 = 1539704094260169810420 := by decide +kernel
set_option maxHeartbeats 0 in
private def linB_5 : linearSlice 667515565537 250 189 = 2283220295761139954877 := by decide +kernel
set_option maxHeartbeats 0 in
private def linB_6 : linearSlice 667515565537 439 334 = 2093083186901175304895 := by decide +kernel
set_option maxHeartbeats 0 in
private def linB_7 : linearSlice 667515565537 773 322 = 1204378937589450490147 := by decide +kernel
private lemma linB_from_6 : linearSlice 667515565537 439 656 = 3297462124490625795042 :=
  linear_combine (x := 667515565537) (l := 439) (a := 334) (b := 322) (u := 2093083186901175304895) (v := 1204378937589450490147)
    (by decide) linB_6 linB_7
private lemma linB_from_5 : linearSlice 667515565537 250 845 = 5580682420251765749919 :=
  linear_combine (x := 667515565537) (l := 250) (a := 189) (b := 656) (u := 2283220295761139954877) (v := 3297462124490625795042)
    (by decide) linB_5 linB_from_6
private lemma linB_from_4 : linearSlice 667515565537 176 919 = 7120386514511935560339 :=
  linear_combine (x := 667515565537) (l := 176) (a := 74) (b := 845) (u := 1539704094260169810420) (v := 5580682420251765749919)
    (by decide) linB_4 linB_from_5
private lemma linB_from_3 : linearSlice 667515565537 136 959 = 8313117359381194166958 :=
  linear_combine (x := 667515565537) (l := 136) (a := 40) (b := 919) (u := 1192730844869258606619) (v := 7120386514511935560339)
    (by decide) linB_3 linB_from_4
private lemma linB_from_2 : linearSlice 667515565537 99 996 = 9866291444844556506762 :=
  linear_combine (x := 667515565537) (l := 99) (a := 37) (b := 959) (u := 1553174085463362339804) (v := 8313117359381194166958)
    (by decide) linB_2 linB_from_3
private lemma linB_from_1 : linearSlice 667515565537 62 1033 = 12348323341874458109953 :=
  linear_combine (x := 667515565537) (l := 62) (a := 37) (b := 996) (u := 2482031897029901603191) (v := 9866291444844556506762)
    (by decide) linB_1 linB_from_2
private lemma linB_all : linearSlice 667515565537 24 1071 = 18316362569669873101824 :=
  linear_combine (x := 667515565537) (l := 24) (a := 38) (b := 1033) (u := 5968039227795414991871) (v := 12348323341874458109953)
    (by decide) linB_0 linB_from_1

set_option maxHeartbeats 0 in
private def rowsAB_24 : pairs 468872968241 24 1 = 91834398220665397043 ∧ pairs 667515565537 24 1 = 186053435219397599000 := by decide +kernel
set_option maxHeartbeats 0 in
private def rowsAB_25 : pairs 468872968241 25 1 = 86014991391506567390 ∧ pairs 667515565537 25 1 = 174256281147035830127 := by decide +kernel
set_option maxHeartbeats 0 in
private def rowsAB_26 : pairs 468872968241 26 1 = 82296541829876102172 ∧ pairs 667515565537 26 1 = 166718096687575972091 := by decide +kernel
set_option maxHeartbeats 0 in
private def rowsAB_27 : pairs 468872968241 27 1 = 77340143938075720329 ∧ pairs 667515565537 27 1 = 156674881872064412947 := by decide +kernel
set_option maxHeartbeats 0 in
private def rowsAB_28 : pairs 468872968241 28 1 = 74149630940418929716 ∧ pairs 667515565537 28 1 = 150210396242335273530 := by decide +kernel
set_option maxHeartbeats 0 in
private def rowsAB_29 : pairs 468872968241 29 1 = 69891423125571926152 ∧ pairs 667515565537 29 1 = 141585271704144838815 := by decide +kernel
set_option maxHeartbeats 0 in
private def rowsAB_30 : pairs 468872968241 30 1 = 60874961301489751273 ∧ pairs 667515565537 30 1 = 123328164724381641452 := by decide +kernel
set_option maxHeartbeats 0 in
private def rowsAB_31 : pairs 468872968241 31 1 = 57832759675455951293 ∧ pairs 667515565537 31 1 = 117172367119900521870 := by decide +kernel
set_option maxHeartbeats 0 in
private def rowsAB_32 : pairs 468872968241 32 2 = 106645842839221733865 ∧ pairs 667515565537 32 2 = 216096254318836288771 := by decide +kernel
set_option maxHeartbeats 0 in
private def rowsAB_34 : pairs 468872968241 34 2 = 94517278245050216754 ∧ pairs 667515565537 34 2 = 191567954634987394053 := by decide +kernel
set_option maxHeartbeats 0 in
private def rowsAB_36 : pairs 468872968241 36 2 = 85550384657960207139 ∧ pairs 667515565537 36 2 = 173447433730049275694 := by decide +kernel
set_option maxHeartbeats 0 in
private def rowsAB_38 : pairs 468872968241 38 2 = 77820139792278155202 ∧ pairs 667515565537 38 2 = 157834440977556931474 := by decide +kernel
set_option maxHeartbeats 0 in
private def rowsAB_40 : pairs 468872968241 40 4 = 135678763203408832121 ∧ pairs 667515565537 40 4 = 275383318104792875929 := by decide +kernel
set_option maxHeartbeats 0 in
private def rowsAB_44 : pairs 468872968241 44 4 = 114513370020708894531 ∧ pairs 667515565537 44 4 = 232695872397310024104 := by decide +kernel
set_option maxHeartbeats 0 in
private def rowsAB_48 : pairs 468872968241 48 4 = 96426980945065718524 ∧ pairs 667515565537 48 4 = 196210502944506138228 := by decide +kernel
set_option maxHeartbeats 0 in
private def rowsAB_52 : pairs 468872968241 52 4 = 83739569639014603314 ∧ pairs 667515565537 52 4 = 170607409388175290189 := by decide +kernel
set_option maxHeartbeats 0 in
private def rowsAB_56 : pairs 468872968241 56 4 = 73149489916561136087 ∧ pairs 667515565537 56 4 = 149207267295502609419 := by decide +kernel
set_option maxHeartbeats 0 in
private def rowsAB_60 : pairs 468872968241 60 4 = 64009426545236299952 ∧ pairs 667515565537 60 4 = 130699536382459270588 := by decide +kernel
set_option maxHeartbeats 0 in
private def rowsAB_64 : pairs 468872968241 64 6 = 81285347341727452373 ∧ pairs 667515565537 64 6 = 166122333378144626775 := by decide +kernel
set_option maxHeartbeats 0 in
private def rowsAB_70 : pairs 468872968241 70 6 = 68440763471781426410 ∧ pairs 667515565537 70 6 = 139875868582527392414 := by decide +kernel
set_option maxHeartbeats 0 in
private def rowsAB_76 : pairs 468872968241 76 6 = 58558157432981397129 ∧ pairs 667515565537 76 6 = 119496678368810945025 := by decide +kernel
set_option maxHeartbeats 0 in
private def rowsAB_82 : pairs 468872968241 82 6 = 50921912195967559619 ∧ pairs 667515565537 82 6 = 103637677852210028577 := by decide +kernel
set_option maxHeartbeats 0 in
private def rowsAB_88 : pairs 468872968241 88 6 = 45149045761027736604 ∧ pairs 667515565537 88 6 = 91617259204147186897 := by decide +kernel
set_option maxHeartbeats 0 in
private def rowsAB_94 : pairs 468872968241 94 6 = 39748229388555606151 ∧ pairs 667515565537 94 6 = 80375740613729964296 := by decide +kernel
set_option maxHeartbeats 0 in
private def rowsAB_100 : pairs 468872968241 100 15 = 81728904940552777143 ∧ pairs 667515565537 100 15 = 164184658285958891503 := by decide +kernel
set_option maxHeartbeats 0 in
private def rowsAB_115 : pairs 468872968241 115 15 = 65842018387506932053 ∧ pairs 667515565537 115 15 = 131035390780420527291 := by decide +kernel
set_option maxHeartbeats 0 in
private def rowsAB_130 : pairs 468872968241 130 15 = 54020740081891525258 ∧ pairs 667515565537 130 15 = 106645197279573118270 := by decide +kernel
set_option maxHeartbeats 0 in
private def rowsAB_145 : pairs 468872968241 145 15 = 45639293631279202972 ∧ pairs 667515565537 145 15 = 89802494207236393168 := by decide +kernel
set_option maxHeartbeats 0 in
private def rowsA_160 : pairs 468872968241 160 30 = 73153677081909952007 := by decide +kernel
set_option maxHeartbeats 0 in
private def rowsB_160 : pairs 667515565537 160 30 = 143844978241639616409 := by decide +kernel
set_option maxHeartbeats 0 in
private def rowsA_190 : pairs 468872968241 190 90 = 135752104085536142829 := by decide +kernel
set_option maxHeartbeats 0 in
private def rowsB_190 : pairs 667515565537 190 90 = 266680076364780881416 := by decide +kernel
set_option maxHeartbeats 0 in
private def rowsA_280 : pairs 468872968241 280 90 = 74010206443225570677 := by decide +kernel
set_option maxHeartbeats 0 in
private def rowsB_280 : pairs 667515565537 280 90 = 145360789534907269011 := by decide +kernel
set_option maxHeartbeats 0 in
private def rowsA_370 : pairs 468872968241 370 240 = 86155621209678080030 := by decide +kernel
set_option maxHeartbeats 0 in
private def rowsB_370 : pairs 667515565537 370 240 = 170981085229377726899 := by decide +kernel
set_option maxHeartbeats 0 in
private def rowsA_610 : pairs 468872968241 610 485 = 24044510466385341657 := by decide +kernel
set_option maxHeartbeats 0 in
private def rowsB_610 : pairs 667515565537 610 485 = 57348386244995351755 := by decide +kernel

private lemma fromA_370 : pairs 468872968241 370 725 = 110200131676063421687 :=
  combine (x := 468872968241) (l := 370) (a := 240) (b := 485) (u := 86155621209678080030) (v := 24044510466385341657)
    (by decide) (by decide) (by decide) (by decide) rowsA_370 rowsA_610
private lemma fromA_280 : pairs 468872968241 280 815 = 184210338119288992364 :=
  combine (x := 468872968241) (l := 280) (a := 90) (b := 725) (u := 74010206443225570677) (v := 110200131676063421687)
    (by decide) (by decide) (by decide) (by decide) rowsA_280 fromA_370
private lemma fromA_190 : pairs 468872968241 190 905 = 319962442204825135193 :=
  combine (x := 468872968241) (l := 190) (a := 90) (b := 815) (u := 135752104085536142829) (v := 184210338119288992364)
    (by decide) (by decide) (by decide) (by decide) rowsA_190 fromA_280
private lemma fromA_160 : pairs 468872968241 160 935 = 393116119286735087200 :=
  combine (x := 468872968241) (l := 160) (a := 30) (b := 905) (u := 73153677081909952007) (v := 319962442204825135193)
    (by decide) (by decide) (by decide) (by decide) rowsA_160 fromA_190
private lemma fromA_145 : pairs 468872968241 145 950 = 438755412918014290172 :=
  combine (x := 468872968241) (l := 145) (a := 15) (b := 935) (u := 45639293631279202972) (v := 393116119286735087200)
    (by decide) (by decide) (by decide) (by decide) rowsAB_145.1 fromA_160
private lemma fromA_130 : pairs 468872968241 130 965 = 492776152999905815430 :=
  combine (x := 468872968241) (l := 130) (a := 15) (b := 950) (u := 54020740081891525258) (v := 438755412918014290172)
    (by decide) (by decide) (by decide) (by decide) rowsAB_130.1 fromA_145
private lemma fromA_115 : pairs 468872968241 115 980 = 558618171387412747483 :=
  combine (x := 468872968241) (l := 115) (a := 15) (b := 965) (u := 65842018387506932053) (v := 492776152999905815430)
    (by decide) (by decide) (by decide) (by decide) rowsAB_115.1 fromA_130
private lemma fromA_100 : pairs 468872968241 100 995 = 640347076327965524626 :=
  combine (x := 468872968241) (l := 100) (a := 15) (b := 980) (u := 81728904940552777143) (v := 558618171387412747483)
    (by decide) (by decide) (by decide) (by decide) rowsAB_100.1 fromA_115
private lemma fromA_94 : pairs 468872968241 94 1001 = 680095305716521130777 :=
  combine (x := 468872968241) (l := 94) (a := 6) (b := 995) (u := 39748229388555606151) (v := 640347076327965524626)
    (by decide) (by decide) (by decide) (by decide) rowsAB_94.1 fromA_100
private lemma fromA_88 : pairs 468872968241 88 1007 = 725244351477548867381 :=
  combine (x := 468872968241) (l := 88) (a := 6) (b := 1001) (u := 45149045761027736604) (v := 680095305716521130777)
    (by decide) (by decide) (by decide) (by decide) rowsAB_88.1 fromA_94
private lemma fromA_82 : pairs 468872968241 82 1013 = 776166263673516427000 :=
  combine (x := 468872968241) (l := 82) (a := 6) (b := 1007) (u := 50921912195967559619) (v := 725244351477548867381)
    (by decide) (by decide) (by decide) (by decide) rowsAB_82.1 fromA_88
private lemma fromA_76 : pairs 468872968241 76 1019 = 834724421106497824129 :=
  combine (x := 468872968241) (l := 76) (a := 6) (b := 1013) (u := 58558157432981397129) (v := 776166263673516427000)
    (by decide) (by decide) (by decide) (by decide) rowsAB_76.1 fromA_82
private lemma fromA_70 : pairs 468872968241 70 1025 = 903165184578279250539 :=
  combine (x := 468872968241) (l := 70) (a := 6) (b := 1019) (u := 68440763471781426410) (v := 834724421106497824129)
    (by decide) (by decide) (by decide) (by decide) rowsAB_70.1 fromA_76
private lemma fromA_64 : pairs 468872968241 64 1031 = 984450531920006702912 :=
  combine (x := 468872968241) (l := 64) (a := 6) (b := 1025) (u := 81285347341727452373) (v := 903165184578279250539)
    (by decide) (by decide) (by decide) (by decide) rowsAB_64.1 fromA_70
private lemma fromA_60 : pairs 468872968241 60 1035 = 1048459958465243002864 :=
  combine (x := 468872968241) (l := 60) (a := 4) (b := 1031) (u := 64009426545236299952) (v := 984450531920006702912)
    (by decide) (by decide) (by decide) (by decide) rowsAB_60.1 fromA_64
private lemma fromA_56 : pairs 468872968241 56 1039 = 1121609448381804138951 :=
  combine (x := 468872968241) (l := 56) (a := 4) (b := 1035) (u := 73149489916561136087) (v := 1048459958465243002864)
    (by decide) (by decide) (by decide) (by decide) rowsAB_56.1 fromA_60
private lemma fromA_52 : pairs 468872968241 52 1043 = 1205349018020818742265 :=
  combine (x := 468872968241) (l := 52) (a := 4) (b := 1039) (u := 83739569639014603314) (v := 1121609448381804138951)
    (by decide) (by decide) (by decide) (by decide) rowsAB_52.1 fromA_56
private lemma fromA_48 : pairs 468872968241 48 1047 = 1301775998965884460789 :=
  combine (x := 468872968241) (l := 48) (a := 4) (b := 1043) (u := 96426980945065718524) (v := 1205349018020818742265)
    (by decide) (by decide) (by decide) (by decide) rowsAB_48.1 fromA_52
private lemma fromA_44 : pairs 468872968241 44 1051 = 1416289368986593355320 :=
  combine (x := 468872968241) (l := 44) (a := 4) (b := 1047) (u := 114513370020708894531) (v := 1301775998965884460789)
    (by decide) (by decide) (by decide) (by decide) rowsAB_44.1 fromA_48
private lemma fromA_40 : pairs 468872968241 40 1055 = 1551968132190002187441 :=
  combine (x := 468872968241) (l := 40) (a := 4) (b := 1051) (u := 135678763203408832121) (v := 1416289368986593355320)
    (by decide) (by decide) (by decide) (by decide) rowsAB_40.1 fromA_44
private lemma fromA_38 : pairs 468872968241 38 1057 = 1629788271982280342643 :=
  combine (x := 468872968241) (l := 38) (a := 2) (b := 1055) (u := 77820139792278155202) (v := 1551968132190002187441)
    (by decide) (by decide) (by decide) (by decide) rowsAB_38.1 fromA_40
private lemma fromA_36 : pairs 468872968241 36 1059 = 1715338656640240549782 :=
  combine (x := 468872968241) (l := 36) (a := 2) (b := 1057) (u := 85550384657960207139) (v := 1629788271982280342643)
    (by decide) (by decide) (by decide) (by decide) rowsAB_36.1 fromA_38
private lemma fromA_34 : pairs 468872968241 34 1061 = 1809855934885290766536 :=
  combine (x := 468872968241) (l := 34) (a := 2) (b := 1059) (u := 94517278245050216754) (v := 1715338656640240549782)
    (by decide) (by decide) (by decide) (by decide) rowsAB_34.1 fromA_36
private lemma fromA_32 : pairs 468872968241 32 1063 = 1916501777724512500401 :=
  combine (x := 468872968241) (l := 32) (a := 2) (b := 1061) (u := 106645842839221733865) (v := 1809855934885290766536)
    (by decide) (by decide) (by decide) (by decide) rowsAB_32.1 fromA_34
private lemma fromA_31 : pairs 468872968241 31 1064 = 1974334537399968451694 :=
  combine (x := 468872968241) (l := 31) (a := 1) (b := 1063) (u := 57832759675455951293) (v := 1916501777724512500401)
    (by decide) (by decide) (by decide) (by decide) rowsAB_31.1 fromA_32
private lemma fromA_30 : pairs 468872968241 30 1065 = 2035209498701458202967 :=
  combine (x := 468872968241) (l := 30) (a := 1) (b := 1064) (u := 60874961301489751273) (v := 1974334537399968451694)
    (by decide) (by decide) (by decide) (by decide) rowsAB_30.1 fromA_31
private lemma fromA_29 : pairs 468872968241 29 1066 = 2105100921827030129119 :=
  combine (x := 468872968241) (l := 29) (a := 1) (b := 1065) (u := 69891423125571926152) (v := 2035209498701458202967)
    (by decide) (by decide) (by decide) (by decide) rowsAB_29.1 fromA_30
private lemma fromA_28 : pairs 468872968241 28 1067 = 2179250552767449058835 :=
  combine (x := 468872968241) (l := 28) (a := 1) (b := 1066) (u := 74149630940418929716) (v := 2105100921827030129119)
    (by decide) (by decide) (by decide) (by decide) rowsAB_28.1 fromA_29
private lemma fromA_27 : pairs 468872968241 27 1068 = 2256590696705524779164 :=
  combine (x := 468872968241) (l := 27) (a := 1) (b := 1067) (u := 77340143938075720329) (v := 2179250552767449058835)
    (by decide) (by decide) (by decide) (by decide) rowsAB_27.1 fromA_28
private lemma fromA_26 : pairs 468872968241 26 1069 = 2338887238535400881336 :=
  combine (x := 468872968241) (l := 26) (a := 1) (b := 1068) (u := 82296541829876102172) (v := 2256590696705524779164)
    (by decide) (by decide) (by decide) (by decide) rowsAB_26.1 fromA_27
private lemma fromA_25 : pairs 468872968241 25 1070 = 2424902229926907448726 :=
  combine (x := 468872968241) (l := 25) (a := 1) (b := 1069) (u := 86014991391506567390) (v := 2338887238535400881336)
    (by decide) (by decide) (by decide) (by decide) rowsAB_25.1 fromA_26
private lemma fromA24 : pairs 468872968241 24 1071 = 2516736628147572845769 :=
  combine (x := 468872968241) (l := 24) (a := 1) (b := 1070) (u := 91834398220665397043) (v := 2424902229926907448726)
    (by decide) (by decide) (by decide) (by decide) rowsAB_24.1 fromA_25

private lemma fromB_370 : pairs 667515565537 370 725 = 228329471474373078654 :=
  combine (x := 667515565537) (l := 370) (a := 240) (b := 485) (u := 170981085229377726899) (v := 57348386244995351755)
    (by decide) (by decide) (by decide) (by decide) rowsB_370 rowsB_610
private lemma fromB_280 : pairs 667515565537 280 815 = 373690261009280347665 :=
  combine (x := 667515565537) (l := 280) (a := 90) (b := 725) (u := 145360789534907269011) (v := 228329471474373078654)
    (by decide) (by decide) (by decide) (by decide) rowsB_280 fromB_370
private lemma fromB_190 : pairs 667515565537 190 905 = 640370337374061229081 :=
  combine (x := 667515565537) (l := 190) (a := 90) (b := 815) (u := 266680076364780881416) (v := 373690261009280347665)
    (by decide) (by decide) (by decide) (by decide) rowsB_190 fromB_280
private lemma fromB_160 : pairs 667515565537 160 935 = 784215315615700845490 :=
  combine (x := 667515565537) (l := 160) (a := 30) (b := 905) (u := 143844978241639616409) (v := 640370337374061229081)
    (by decide) (by decide) (by decide) (by decide) rowsB_160 fromB_190
private lemma fromB_145 : pairs 667515565537 145 950 = 874017809822937238658 :=
  combine (x := 667515565537) (l := 145) (a := 15) (b := 935) (u := 89802494207236393168) (v := 784215315615700845490)
    (by decide) (by decide) (by decide) (by decide) rowsAB_145.2 fromB_160
private lemma fromB_130 : pairs 667515565537 130 965 = 980663007102510356928 :=
  combine (x := 667515565537) (l := 130) (a := 15) (b := 950) (u := 106645197279573118270) (v := 874017809822937238658)
    (by decide) (by decide) (by decide) (by decide) rowsAB_130.2 fromB_145
private lemma fromB_115 : pairs 667515565537 115 980 = 1111698397882930884219 :=
  combine (x := 667515565537) (l := 115) (a := 15) (b := 965) (u := 131035390780420527291) (v := 980663007102510356928)
    (by decide) (by decide) (by decide) (by decide) rowsAB_115.2 fromB_130
private lemma fromB_100 : pairs 667515565537 100 995 = 1275883056168889775722 :=
  combine (x := 667515565537) (l := 100) (a := 15) (b := 980) (u := 164184658285958891503) (v := 1111698397882930884219)
    (by decide) (by decide) (by decide) (by decide) rowsAB_100.2 fromB_115
private lemma fromB_94 : pairs 667515565537 94 1001 = 1356258796782619740018 :=
  combine (x := 667515565537) (l := 94) (a := 6) (b := 995) (u := 80375740613729964296) (v := 1275883056168889775722)
    (by decide) (by decide) (by decide) (by decide) rowsAB_94.2 fromB_100
private lemma fromB_88 : pairs 667515565537 88 1007 = 1447876055986766926915 :=
  combine (x := 667515565537) (l := 88) (a := 6) (b := 1001) (u := 91617259204147186897) (v := 1356258796782619740018)
    (by decide) (by decide) (by decide) (by decide) rowsAB_88.2 fromB_94
private lemma fromB_82 : pairs 667515565537 82 1013 = 1551513733838976955492 :=
  combine (x := 667515565537) (l := 82) (a := 6) (b := 1007) (u := 103637677852210028577) (v := 1447876055986766926915)
    (by decide) (by decide) (by decide) (by decide) rowsAB_82.2 fromB_88
private lemma fromB_76 : pairs 667515565537 76 1019 = 1671010412207787900517 :=
  combine (x := 667515565537) (l := 76) (a := 6) (b := 1013) (u := 119496678368810945025) (v := 1551513733838976955492)
    (by decide) (by decide) (by decide) (by decide) rowsAB_76.2 fromB_82
private lemma fromB_70 : pairs 667515565537 70 1025 = 1810886280790315292931 :=
  combine (x := 667515565537) (l := 70) (a := 6) (b := 1019) (u := 139875868582527392414) (v := 1671010412207787900517)
    (by decide) (by decide) (by decide) (by decide) rowsAB_70.2 fromB_76
private lemma fromB_64 : pairs 667515565537 64 1031 = 1977008614168459919706 :=
  combine (x := 667515565537) (l := 64) (a := 6) (b := 1025) (u := 166122333378144626775) (v := 1810886280790315292931)
    (by decide) (by decide) (by decide) (by decide) rowsAB_64.2 fromB_70
private lemma fromB_60 : pairs 667515565537 60 1035 = 2107708150550919190294 :=
  combine (x := 667515565537) (l := 60) (a := 4) (b := 1031) (u := 130699536382459270588) (v := 1977008614168459919706)
    (by decide) (by decide) (by decide) (by decide) rowsAB_60.2 fromB_64
private lemma fromB_56 : pairs 667515565537 56 1039 = 2256915417846421799713 :=
  combine (x := 667515565537) (l := 56) (a := 4) (b := 1035) (u := 149207267295502609419) (v := 2107708150550919190294)
    (by decide) (by decide) (by decide) (by decide) rowsAB_56.2 fromB_60
private lemma fromB_52 : pairs 667515565537 52 1043 = 2427522827234597089902 :=
  combine (x := 667515565537) (l := 52) (a := 4) (b := 1039) (u := 170607409388175290189) (v := 2256915417846421799713)
    (by decide) (by decide) (by decide) (by decide) rowsAB_52.2 fromB_56
private lemma fromB_48 : pairs 667515565537 48 1047 = 2623733330179103228130 :=
  combine (x := 667515565537) (l := 48) (a := 4) (b := 1043) (u := 196210502944506138228) (v := 2427522827234597089902)
    (by decide) (by decide) (by decide) (by decide) rowsAB_48.2 fromB_52
private lemma fromB_44 : pairs 667515565537 44 1051 = 2856429202576413252234 :=
  combine (x := 667515565537) (l := 44) (a := 4) (b := 1047) (u := 232695872397310024104) (v := 2623733330179103228130)
    (by decide) (by decide) (by decide) (by decide) rowsAB_44.2 fromB_48
private lemma fromB_40 : pairs 667515565537 40 1055 = 3131812520681206128163 :=
  combine (x := 667515565537) (l := 40) (a := 4) (b := 1051) (u := 275383318104792875929) (v := 2856429202576413252234)
    (by decide) (by decide) (by decide) (by decide) rowsAB_40.2 fromB_44
private lemma fromB_38 : pairs 667515565537 38 1057 = 3289646961658763059637 :=
  combine (x := 667515565537) (l := 38) (a := 2) (b := 1055) (u := 157834440977556931474) (v := 3131812520681206128163)
    (by decide) (by decide) (by decide) (by decide) rowsAB_38.2 fromB_40
private lemma fromB_36 : pairs 667515565537 36 1059 = 3463094395388812335331 :=
  combine (x := 667515565537) (l := 36) (a := 2) (b := 1057) (u := 173447433730049275694) (v := 3289646961658763059637)
    (by decide) (by decide) (by decide) (by decide) rowsAB_36.2 fromB_38
private lemma fromB_34 : pairs 667515565537 34 1061 = 3654662350023799729384 :=
  combine (x := 667515565537) (l := 34) (a := 2) (b := 1059) (u := 191567954634987394053) (v := 3463094395388812335331)
    (by decide) (by decide) (by decide) (by decide) rowsAB_34.2 fromB_36
private lemma fromB_32 : pairs 667515565537 32 1063 = 3870758604342636018155 :=
  combine (x := 667515565537) (l := 32) (a := 2) (b := 1061) (u := 216096254318836288771) (v := 3654662350023799729384)
    (by decide) (by decide) (by decide) (by decide) rowsAB_32.2 fromB_34
private lemma fromB_31 : pairs 667515565537 31 1064 = 3987930971462536540025 :=
  combine (x := 667515565537) (l := 31) (a := 1) (b := 1063) (u := 117172367119900521870) (v := 3870758604342636018155)
    (by decide) (by decide) (by decide) (by decide) rowsAB_31.2 fromB_32
private lemma fromB_30 : pairs 667515565537 30 1065 = 4111259136186918181477 :=
  combine (x := 667515565537) (l := 30) (a := 1) (b := 1064) (u := 123328164724381641452) (v := 3987930971462536540025)
    (by decide) (by decide) (by decide) (by decide) rowsAB_30.2 fromB_31
private lemma fromB_29 : pairs 667515565537 29 1066 = 4252844407891063020292 :=
  combine (x := 667515565537) (l := 29) (a := 1) (b := 1065) (u := 141585271704144838815) (v := 4111259136186918181477)
    (by decide) (by decide) (by decide) (by decide) rowsAB_29.2 fromB_30
private lemma fromB_28 : pairs 667515565537 28 1067 = 4403054804133398293822 :=
  combine (x := 667515565537) (l := 28) (a := 1) (b := 1066) (u := 150210396242335273530) (v := 4252844407891063020292)
    (by decide) (by decide) (by decide) (by decide) rowsAB_28.2 fromB_29
private lemma fromB_27 : pairs 667515565537 27 1068 = 4559729686005462706769 :=
  combine (x := 667515565537) (l := 27) (a := 1) (b := 1067) (u := 156674881872064412947) (v := 4403054804133398293822)
    (by decide) (by decide) (by decide) (by decide) rowsAB_27.2 fromB_28
private lemma fromB_26 : pairs 667515565537 26 1069 = 4726447782693038678860 :=
  combine (x := 667515565537) (l := 26) (a := 1) (b := 1068) (u := 166718096687575972091) (v := 4559729686005462706769)
    (by decide) (by decide) (by decide) (by decide) rowsAB_26.2 fromB_27
private lemma fromB_25 : pairs 667515565537 25 1070 = 4900704063840074508987 :=
  combine (x := 667515565537) (l := 25) (a := 1) (b := 1069) (u := 174256281147035830127) (v := 4726447782693038678860)
    (by decide) (by decide) (by decide) (by decide) rowsAB_25.2 fromB_26
private lemma fromB24 : pairs 667515565537 24 1071 = 5086757499059472107987 :=
  combine (x := 667515565537) (l := 24) (a := 1) (b := 1070) (u := 186053435219397599000) (v := 4900704063840074508987)
    (by decide) (by decide) (by decide) (by decide) rowsAB_24.2 fromB_25

set_option maxHeartbeats 0 in
private def segSum_0 : segFirst 0 (segSieve true 0 1048576 229) 1048576 = 156592635693 := by decide +kernel
private lemma segP_0 : P 2097151 = 156592635694 :=
  segP_zero_step (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide) segSum_0
set_option maxHeartbeats 0 in
private def semiA_0_0 : segSemi 468872968241 0 1048576 229 1 111788 38430 = 181692751512137748456 := by decide +kernel
private lemma costA_0_0 : ∑ i ∈ Ico 111788 150218, cost 468872968241 (2 * i + 1) = 181692751512137748456 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide) (by decide +kernel) (by decide) semiA_0_0
set_option maxHeartbeats 0 in
private def semiA_0_1 : segSemi 468872968241 0 1048576 229 1 150218 38431 = 135181802698698486362 := by decide +kernel
private lemma costA_0_1 : ∑ i ∈ Ico 150218 188649, cost 468872968241 (2 * i + 1) = 135181802698698486362 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide) (by decide +kernel) (by decide) semiA_0_1
set_option maxHeartbeats 0 in
private def semiA_0_2 : segSemi 468872968241 0 1048576 229 1 188649 38430 = 99840983984988243135 := by decide +kernel
private lemma costA_0_2 : ∑ i ∈ Ico 188649 227079, cost 468872968241 (2 * i + 1) = 99840983984988243135 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide) (by decide +kernel) (by decide) semiA_0_2
set_option maxHeartbeats 0 in
private def semiA_0_3 : segSemi 468872968241 0 1048576 229 1 227079 38431 = 71187499678854079618 := by decide +kernel
private lemma costA_0_3 : ∑ i ∈ Ico 227079 265510, cost 468872968241 (2 * i + 1) = 71187499678854079618 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide) (by decide +kernel) (by decide) semiA_0_3
set_option maxHeartbeats 0 in
private def semiA_0_4 : segSemi 468872968241 0 1048576 229 1 265510 38430 = 43176640470750009741 := by decide +kernel
private lemma costA_0_4 : ∑ i ∈ Ico 265510 303940, cost 468872968241 (2 * i + 1) = 43176640470750009741 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide) (by decide +kernel) (by decide) semiA_0_4
set_option maxHeartbeats 0 in
private def semiA_0_5 : segSemi 468872968241 0 1048576 229 1 303940 38431 = 14815384571237187500 := by decide +kernel
private lemma costA_0_5 : ∑ i ∈ Ico 303940 342371, cost 468872968241 (2 * i + 1) = 14815384571237187500 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide) (by decide +kernel) (by decide) semiA_0_5
set_option maxHeartbeats 0 in
private def semiB_0_0 : segSemi 667515565537 0 1048576 229 1 159148 41560 = 277816228682451529139 := by decide +kernel
private lemma costB_0_0 : ∑ i ∈ Ico 159148 200708, cost 667515565537 (2 * i + 1) = 277816228682451529139 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide) (by decide +kernel) (by decide) semiB_0_0
set_option maxHeartbeats 0 in
private def semiB_0_1 : segSemi 667515565537 0 1048576 229 1 200708 41560 = 212718389495788196340 := by decide +kernel
private lemma costB_0_1 : ∑ i ∈ Ico 200708 242268, cost 667515565537 (2 * i + 1) = 212718389495788196340 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide) (by decide +kernel) (by decide) semiB_0_1
set_option maxHeartbeats 0 in
private def semiB_0_2 : segSemi 667515565537 0 1048576 229 1 242268 41560 = 160592842546971634895 := by decide +kernel
private lemma costB_0_2 : ∑ i ∈ Ico 242268 283828, cost 667515565537 (2 * i + 1) = 160592842546971634895 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide) (by decide +kernel) (by decide) semiB_0_2
set_option maxHeartbeats 0 in
private def semiB_0_3 : segSemi 667515565537 0 1048576 229 1 283828 41560 = 115355311896326091084 := by decide +kernel
private lemma costB_0_3 : ∑ i ∈ Ico 283828 325388, cost 667515565537 (2 * i + 1) = 115355311896326091084 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide) (by decide +kernel) (by decide) semiB_0_3
set_option maxHeartbeats 0 in
private def semiB_0_4 : segSemi 667515565537 0 1048576 229 1 325388 41560 = 70761579070666852178 := by decide +kernel
private lemma costB_0_4 : ∑ i ∈ Ico 325388 366948, cost 667515565537 (2 * i + 1) = 70761579070666852178 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide) (by decide +kernel) (by decide) semiB_0_4
set_option maxHeartbeats 0 in
private def semiB_0_5 : segSemi 667515565537 0 1048576 229 1 366948 41560 = 24218672784455925003 := by decide +kernel
private lemma costB_0_5 : ∑ i ∈ Ico 366948 408508, cost 667515565537 (2 * i + 1) = 24218672784455925003 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide) (by decide +kernel) (by decide) semiB_0_5
set_option maxHeartbeats 0 in
private def segC_1_a0 : segFirst 1048576 (segSieve true 1048576 1048576 309) 1048576 = 440354051430 ∧
    segSemi 468872968241 1048576 1048576 309 156592635694 55894 27947 = 258499454613050861519 := by decide +kernel
private lemma segP_1 : P 4194303 = 596946687124 :=
  segP_step (by decide) (by decide) le_rfl (by decide +kernel) (by decide) (by decide) (by decide) segP_0 segC_1_a0.1
private lemma costA_1_0 : ∑ i ∈ Ico 55894 83841, cost 468872968241 (2 * i + 1) = 258499454613050861519 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨by decide, 2097151, by decide, segP_0⟩) (by decide) (by decide) (by decide +kernel) (by decide) segC_1_a0.2
set_option maxHeartbeats 0 in
private def semiA_1_1 : segSemi 468872968241 1048576 1048576 309 156592635694 83841 27947 = 181716510528175892253 := by decide +kernel
private lemma costA_1_1 : ∑ i ∈ Ico 83841 111788, cost 468872968241 (2 * i + 1) = 181716510528175892253 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨by decide, 2097151, by decide, segP_0⟩) (by decide) (by decide) (by decide +kernel) (by decide) semiA_1_1
set_option maxHeartbeats 0 in
private def semiB_1_0 : segSemi 667515565537 1048576 1048576 309 156592635694 79574 39787 = 506988652771692130516 := by decide +kernel
private lemma costB_1_0 : ∑ i ∈ Ico 79574 119361, cost 667515565537 (2 * i + 1) = 506988652771692130516 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨by decide, 2097151, by decide, segP_0⟩) (by decide) (by decide) (by decide +kernel) (by decide) semiB_1_0
set_option maxHeartbeats 0 in
private def semiB_1_1 : segSemi 667515565537 1048576 1048576 309 156592635694 119361 39787 = 354758104205425209644 := by decide +kernel
private lemma costB_1_1 : ∑ i ∈ Ico 119361 159148, cost 667515565537 (2 * i + 1) = 354758104205425209644 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨by decide, 2097151, by decide, segP_0⟩) (by decide) (by decide) (by decide +kernel) (by decide) semiB_1_1
set_option maxHeartbeats 0 in
private def segC_2_a : segFirst 2097152 (segSieve true 2097152 1048576 368) 1048576 = 710081191937 ∧
    segSemi 468872968241 2097152 1048576 368 596946687124 37263 18631 = 260502371360452328641 := by decide +kernel
private lemma segP_2 : P 6291455 = 1307027879061 :=
  segP_step (by decide) (by decide) le_rfl (by decide +kernel) (by decide) (by decide) (by decide) segP_1 segC_2_a.1
private lemma costA_2 : ∑ i ∈ Ico 37263 55894, cost 468872968241 (2 * i + 1) = 260502371360452328641 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨by decide, 4194303, by decide, segP_1⟩) (by decide) (by decide) (by decide +kernel) (by decide) segC_2_a.2
set_option maxHeartbeats 0 in
private def semiB_2 : segSemi 667515565537 2097152 1048576 368 596946687124 53049 26525 = 512716776608773853091 := by decide +kernel
private lemma costB_2 : ∑ i ∈ Ico 53049 79574, cost 667515565537 (2 * i + 1) = 512716776608773853091 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨by decide, 4194303, by decide, segP_1⟩) (by decide) (by decide) (by decide +kernel) (by decide) semiB_2
set_option maxHeartbeats 0 in
private def segC_3 : segFirst 3145728 (segSieve true 3145728 1048576 418) 1048576 = 973283799353 ∧
    segSemi 468872968241 3145728 1048576 418 1307027879061 27947 9316 = 186513092280435231685 ∧
    segSemi 667515565537 3145728 1048576 418 1307027879061 39787 13262 = 366678034359816515509 := by decide +kernel
private lemma segP_3 : P 8388607 = 2280311678414 :=
  segP_step (by decide) (by decide) le_rfl (by decide +kernel) (by decide) (by decide) (by decide) segP_2 segC_3.1
private lemma costA_3 : ∑ i ∈ Ico 27947 37263, cost 468872968241 (2 * i + 1) = 186513092280435231685 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨by decide, 6291455, by decide, segP_2⟩) (by decide) (by decide) (by decide +kernel) (by decide) segC_3.2.1
private lemma costB_3 : ∑ i ∈ Ico 39787 53049, cost 667515565537 (2 * i + 1) = 366678034359816515509 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨by decide, 6291455, by decide, segP_2⟩) (by decide) (by decide) (by decide +kernel) (by decide) segC_3.2.2
set_option maxHeartbeats 0 in
private def segC_4 : segFirst 4194304 (segSieve true 4194304 1048576 457) 1048576 = 1231702376621 ∧
    segSemi 468872968241 4194304 1048576 457 2280311678414 22358 5589 = 144518845273871742047 ∧
    segSemi 667515565537 4194304 1048576 457 2280311678414 31830 7957 = 283834371291287157967 := by decide +kernel
private lemma segP_4 : P 10485759 = 3512014055035 :=
  segP_step (by decide) (by decide) le_rfl (by decide +kernel) (by decide) (by decide) (by decide) segP_3 segC_4.1
private lemma costA_4 : ∑ i ∈ Ico 22358 27947, cost 468872968241 (2 * i + 1) = 144518845273871742047 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨by decide, 8388607, by decide, segP_3⟩) (by decide) (by decide) (by decide +kernel) (by decide) segC_4.2.1
private lemma costB_4 : ∑ i ∈ Ico 31830 39787, cost 667515565537 (2 * i + 1) = 283834371291287157967 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨by decide, 8388607, by decide, segP_3⟩) (by decide) (by decide) (by decide +kernel) (by decide) segC_4.2.2
set_option maxHeartbeats 0 in
private def segC_5 : segFirst 5242880 (segSieve true 5242880 1048576 497) 1048576 = 1488016246095 ∧
    segSemi 468872968241 5242880 1048576 497 3512014055035 18631 3727 = 119885230864850989397 ∧
    segSemi 667515565537 5242880 1048576 497 3512014055035 26525 5305 = 236308351197775583485 := by decide +kernel
private lemma segP_5 : P 12582911 = 5000030301130 :=
  segP_step (by decide) (by decide) le_rfl (by decide +kernel) (by decide) (by decide) (by decide) segP_4 segC_5.1
private lemma costA_5 : ∑ i ∈ Ico 18631 22358, cost 468872968241 (2 * i + 1) = 119885230864850989397 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨by decide, 10485759, by decide, segP_4⟩) (by decide) (by decide) (by decide +kernel) (by decide) segC_5.2.1
private lemma costB_5 : ∑ i ∈ Ico 26525 31830, cost 667515565537 (2 * i + 1) = 236308351197775583485 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨by decide, 10485759, by decide, segP_4⟩) (by decide) (by decide) (by decide +kernel) (by decide) segC_5.2.2
set_option maxHeartbeats 0 in
private def segC_6 : segFirst 6291456 (segSieve true 6291456 1048576 531) 1048576 = 1739203247030 ∧
    segSemi 468872968241 6291456 1048576 531 5000030301130 15970 2661 = 103970886070219319178 ∧
    segSemi 667515565537 6291456 1048576 531 5000030301130 22735 3790 = 198486077398053799010 := by decide +kernel
private lemma segP_6 : P 14680063 = 6739233548160 :=
  segP_step (by decide) (by decide) le_rfl (by decide +kernel) (by decide) (by decide) (by decide) segP_5 segC_6.1
private lemma costA_6 : ∑ i ∈ Ico 15970 18631, cost 468872968241 (2 * i + 1) = 103970886070219319178 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨by decide, 12582911, by decide, segP_5⟩) (by decide) (by decide) (by decide +kernel) (by decide) segC_6.2.1
private lemma costB_6 : ∑ i ∈ Ico 22735 26525, cost 667515565537 (2 * i + 1) = 198486077398053799010 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨by decide, 12582911, by decide, segP_5⟩) (by decide) (by decide) (by decide +kernel) (by decide) segC_6.2.2
set_option maxHeartbeats 0 in
private def segC_7 : segFirst 7340032 (segSieve true 7340032 1048576 564) 1048576 = 1989835144862 ∧
    segSemi 468872968241 7340032 1048576 564 6739233548160 13974 1996 = 86407080895518068974 ∧
    segSemi 667515565537 7340032 1048576 564 6739233548160 19894 2841 = 173860403126655178306 := by decide +kernel
private lemma segP_7 : P 16777215 = 8729068693022 :=
  segP_step (by decide) (by decide) le_rfl (by decide +kernel) (by decide) (by decide) (by decide) segP_6 segC_7.1
private lemma costA_7 : ∑ i ∈ Ico 13974 15970, cost 468872968241 (2 * i + 1) = 86407080895518068974 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨by decide, 14680063, by decide, segP_6⟩) (by decide) (by decide) (by decide +kernel) (by decide) segC_7.2.1
private lemma costB_7 : ∑ i ∈ Ico 19894 22735, cost 667515565537 (2 * i + 1) = 173860403126655178306 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨by decide, 14680063, by decide, segP_6⟩) (by decide) (by decide) (by decide +kernel) (by decide) segC_7.2.2
set_option maxHeartbeats 0 in
private def segC_8 : segFirst 8388608 (segSieve true 8388608 1048576 593) 1048576 = 2240456963862 ∧
    segSemi 468872968241 8388608 1048576 593 8729068693022 12421 1553 = 78336810290399719521 ∧
    segSemi 667515565537 8388608 1048576 593 8729068693022 17683 2211 = 151882041427326082857 := by decide +kernel
private lemma segP_8 : P 18874367 = 10969525656884 :=
  segP_step (by decide) (by decide) le_rfl (by decide +kernel) (by decide) (by decide) (by decide) segP_7 segC_8.1
private lemma costA_8 : ∑ i ∈ Ico 12421 13974, cost 468872968241 (2 * i + 1) = 78336810290399719521 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨by decide, 16777215, by decide, segP_7⟩) (by decide) (by decide) (by decide +kernel) (by decide) segC_8.2.1
private lemma costB_8 : ∑ i ∈ Ico 17683 19894, cost 667515565537 (2 * i + 1) = 151882041427326082857 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨by decide, 16777215, by decide, segP_7⟩) (by decide) (by decide) (by decide +kernel) (by decide) segC_8.2.2
set_option maxHeartbeats 0 in
private def segC_9 : segFirst 9437184 (segSieve true 9437184 1048576 619) 1048576 = 2483477874351 ∧
    segSemi 468872968241 9437184 1048576 619 10969525656884 11179 1242 = 69899987874863659861 ∧
    segSemi 667515565537 9437184 1048576 619 10969525656884 15915 1768 = 141435048916223475638 := by decide +kernel
private lemma segP_9 : P 20971519 = 13453003531235 :=
  segP_step (by decide) (by decide) le_rfl (by decide +kernel) (by decide) (by decide) (by decide) segP_8 segC_9.1
private lemma costA_9 : ∑ i ∈ Ico 11179 12421, cost 468872968241 (2 * i + 1) = 69899987874863659861 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨by decide, 18874367, by decide, segP_8⟩) (by decide) (by decide) (by decide +kernel) (by decide) segC_9.2.1
private lemma costB_9 : ∑ i ∈ Ico 15915 17683, cost 667515565537 (2 * i + 1) = 141435048916223475638 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨by decide, 18874367, by decide, segP_8⟩) (by decide) (by decide) (by decide +kernel) (by decide) segC_9.2.2
set_option maxHeartbeats 0 in
private def segC_10 : segFirst 10485760 (segSieve true 10485760 1048576 647) 1048576 = 2732187408275 ∧
    segSemi 468872968241 10485760 1048576 647 13453003531235 10163 1016 = 65393016914807231821 ∧
    segSemi 667515565537 10485760 1048576 647 13453003531235 14468 1447 = 120814947180599042814 := by decide +kernel
private lemma segP_10 : P 23068671 = 16185190939510 :=
  segP_step (by decide) (by decide) le_rfl (by decide +kernel) (by decide) (by decide) (by decide) segP_9 segC_10.1
private lemma costA_10 : ∑ i ∈ Ico 10163 11179, cost 468872968241 (2 * i + 1) = 65393016914807231821 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨by decide, 20971519, by decide, segP_9⟩) (by decide) (by decide) (by decide +kernel) (by decide) segC_10.2.1
private lemma costB_10 : ∑ i ∈ Ico 14468 15915, cost 667515565537 (2 * i + 1) = 120814947180599042814 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨by decide, 20971519, by decide, segP_9⟩) (by decide) (by decide) (by decide +kernel) (by decide) segC_10.2.2
set_option maxHeartbeats 0 in
private def segC_11 : segFirst 11534336 (segSieve true 11534336 1048576 672) 1048576 = 2974719016742 ∧
    segSemi 468872968241 11534336 1048576 672 16185190939510 9316 847 = 56438712315710469532 ∧
    segSemi 667515565537 11534336 1048576 672 16185190939510 13262 1206 = 115974889873093584755 := by decide +kernel
private lemma segP_11 : P 25165823 = 19159909956252 :=
  segP_step (by decide) (by decide) le_rfl (by decide +kernel) (by decide) (by decide) (by decide) segP_10 segC_11.1
private lemma costA_11 : ∑ i ∈ Ico 9316 10163, cost 468872968241 (2 * i + 1) = 56438712315710469532 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨by decide, 23068671, by decide, segP_10⟩) (by decide) (by decide) (by decide +kernel) (by decide) segC_11.2.1
private lemma costB_11 : ∑ i ∈ Ico 13262 14468, cost 667515565537 (2 * i + 1) = 115974889873093584755 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨by decide, 23068671, by decide, segP_10⟩) (by decide) (by decide) (by decide +kernel) (by decide) segC_11.2.2
set_option maxHeartbeats 0 in
private def segC_12 : segFirst 12582912 (segSieve true 12582912 1048576 693) 1048576 = 3217930566975 ∧
    segSemi 468872968241 12582912 1048576 693 19159909956252 8599 717 = 55223456299127316982 ∧
    segSemi 667515565537 12582912 1048576 693 19159909956252 12242 1020 = 102733584349049358113 := by decide +kernel
private lemma segP_12 : P 27262975 = 22377840523227 :=
  segP_step (by decide) (by decide) le_rfl (by decide +kernel) (by decide) (by decide) (by decide) segP_11 segC_12.1
private lemma costA_12 : ∑ i ∈ Ico 8599 9316, cost 468872968241 (2 * i + 1) = 55223456299127316982 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨by decide, 25165823, by decide, segP_11⟩) (by decide) (by decide) (by decide +kernel) (by decide) segC_12.2.1
private lemma costB_12 : ∑ i ∈ Ico 12242 13262, cost 667515565537 (2 * i + 1) = 102733584349049358113 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨by decide, 25165823, by decide, segP_11⟩) (by decide) (by decide) (by decide +kernel) (by decide) segC_12.2.2
set_option maxHeartbeats 0 in
private def segC_13 : segFirst 13631488 (segSieve true 13631488 1048576 715) 1048576 = 3460411146985 ∧
    segSemi 468872968241 13631488 1048576 715 22377840523227 7985 614 = 48201360641411877742 ∧
    segSemi 667515565537 13631488 1048576 715 22377840523227 11368 874 = 100397777163009006759 := by decide +kernel
private lemma segP_13 : P 29360127 = 25838251670212 :=
  segP_step (by decide) (by decide) le_rfl (by decide +kernel) (by decide) (by decide) (by decide) segP_12 segC_13.1
private lemma costA_13 : ∑ i ∈ Ico 7985 8599, cost 468872968241 (2 * i + 1) = 48201360641411877742 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨by decide, 27262975, by decide, segP_12⟩) (by decide) (by decide) (by decide +kernel) (by decide) segC_13.2.1
private lemma costB_13 : ∑ i ∈ Ico 11368 12242, cost 667515565537 (2 * i + 1) = 100397777163009006759 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨by decide, 27262975, by decide, segP_12⟩) (by decide) (by decide) (by decide +kernel) (by decide) segC_13.2.2
set_option maxHeartbeats 0 in
private def segC_14 : segFirst 14680064 (segSieve true 14680064 1048576 738) 1048576 = 3701757199137 ∧
    segSemi 468872968241 14680064 1048576 738 25838251670212 7453 532 = 48136016262604576246 ∧
    segSemi 667515565537 14680064 1048576 738 25838251670212 10610 758 = 94043553339229078653 := by decide +kernel
private lemma segP_14 : P 31457279 = 29540008869349 :=
  segP_step (by decide) (by decide) le_rfl (by decide +kernel) (by decide) (by decide) (by decide) segP_13 segC_14.1
private lemma costA_14 : ∑ i ∈ Ico 7453 7985, cost 468872968241 (2 * i + 1) = 48136016262604576246 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨by decide, 29360127, by decide, segP_13⟩) (by decide) (by decide) (by decide +kernel) (by decide) segC_14.2.1
private lemma costB_14 : ∑ i ∈ Ico 10610 11368, cost 667515565537 (2 * i + 1) = 94043553339229078653 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨by decide, 29360127, by decide, segP_13⟩) (by decide) (by decide) (by decide +kernel) (by decide) segC_14.2.2
set_option maxHeartbeats 0 in
private def segC_15 : segFirst 15728640 (segSieve true 15728640 1048576 760) 1048576 = 3943077152163 ∧
    segSemi 468872968241 15728640 1048576 760 29540008869349 6987 466 = 43457097134578460543 ∧
    segSemi 667515565537 15728640 1048576 760 29540008869349 9947 663 = 87230211967636236504 := by decide +kernel
private lemma segP_15 : P 33554431 = 33483086021512 :=
  segP_step (by decide) (by decide) le_rfl (by decide +kernel) (by decide) (by decide) (by decide) segP_14 segC_15.1
private lemma costA_15 : ∑ i ∈ Ico 6987 7453, cost 468872968241 (2 * i + 1) = 43457097134578460543 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨by decide, 31457279, by decide, segP_14⟩) (by decide) (by decide) (by decide +kernel) (by decide) segC_15.2.1
private lemma costB_15 : ∑ i ∈ Ico 9947 10610, cost 667515565537 (2 * i + 1) = 87230211967636236504 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨by decide, 31457279, by decide, segP_14⟩) (by decide) (by decide) (by decide +kernel) (by decide) segC_15.2.2
set_option maxHeartbeats 0 in
private def segC_16 : segFirst 16777216 (segSieve true 16777216 1048576 781) 1048576 = 4171968613164 ∧
    segSemi 468872968241 16777216 1048576 781 33483086021512 6576 411 = 41360832048908684790 ∧
    segSemi 667515565537 16777216 1048576 781 33483086021512 9362 585 = 77309620722811125953 := by decide +kernel
private lemma segP_16 : P 35651583 = 37655054634676 :=
  segP_step (by decide) (by decide) le_rfl (by decide +kernel) (by decide) (by decide) (by decide) segP_15 segC_16.1
private lemma costA_16 : ∑ i ∈ Ico 6576 6987, cost 468872968241 (2 * i + 1) = 41360832048908684790 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨by decide, 33554431, by decide, segP_15⟩) (by decide) (by decide) (by decide +kernel) (by decide) segC_16.2.1
private lemma costB_16 : ∑ i ∈ Ico 9362 9947, cost 667515565537 (2 * i + 1) = 77309620722811125953 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨by decide, 33554431, by decide, segP_15⟩) (by decide) (by decide) (by decide +kernel) (by decide) segC_16.2.2
set_option maxHeartbeats 0 in
private def segC_17 : segFirst 17825792 (segSieve true 17825792 1048576 801) 1048576 = 4418679828876 ∧
    segSemi 468872968241 17825792 1048576 801 37655054634676 6210 366 = 41741189850550036065 ∧
    segSemi 667515565537 17825792 1048576 801 37655054634676 8842 520 = 76054528053802771582 := by decide +kernel
private lemma segP_17 : P 37748735 = 42073734463552 :=
  segP_step (by decide) (by decide) le_rfl (by decide +kernel) (by decide) (by decide) (by decide) segP_16 segC_17.1
private lemma costA_17 : ∑ i ∈ Ico 6210 6576, cost 468872968241 (2 * i + 1) = 41741189850550036065 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨by decide, 35651583, by decide, segP_16⟩) (by decide) (by decide) (by decide +kernel) (by decide) segC_17.2.1
private lemma costB_17 : ∑ i ∈ Ico 8842 9362, cost 667515565537 (2 * i + 1) = 76054528053802771582 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨by decide, 35651583, by decide, segP_16⟩) (by decide) (by decide) (by decide +kernel) (by decide) segC_17.2.2
set_option maxHeartbeats 0 in
private def segC_18 : segFirst 18874368 (segSieve true 18874368 1048576 821) 1048576 = 4665468330324 ∧
    segSemi 468872968241 18874368 1048576 821 42073734463552 5884 326 = 39173593369360567619 ∧
    segSemi 667515565537 18874368 1048576 821 42073734463552 8376 466 = 73193208690555832191 := by decide +kernel
private lemma segP_18 : P 39845887 = 46739202793876 :=
  segP_step (by decide) (by decide) le_rfl (by decide +kernel) (by decide) (by decide) (by decide) segP_17 segC_18.1
private lemma costA_18 : ∑ i ∈ Ico 5884 6210, cost 468872968241 (2 * i + 1) = 39173593369360567619 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨by decide, 37748735, by decide, segP_17⟩) (by decide) (by decide) (by decide +kernel) (by decide) segC_18.2.1
private lemma costB_18 : ∑ i ∈ Ico 8376 8842, cost 667515565537 (2 * i + 1) = 73193208690555832191 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨by decide, 37748735, by decide, segP_17⟩) (by decide) (by decide) (by decide +kernel) (by decide) segC_18.2.2
set_option maxHeartbeats 0 in
private def segC_19 : segFirst 19922944 (segSieve true 19922944 1048576 840) 1048576 = 4886530208672 ∧
    segSemi 468872968241 19922944 1048576 840 46739202793876 5589 295 = 30431783623057799707 ∧
    segSemi 667515565537 19922944 1048576 840 46739202793876 7957 419 = 64942693100857157882 := by decide +kernel
private lemma segP_19 : P 41943039 = 51625733002548 :=
  segP_step (by decide) (by decide) le_rfl (by decide +kernel) (by decide) (by decide) (by decide) segP_18 segC_19.1
private lemma costA_19 : ∑ i ∈ Ico 5589 5884, cost 468872968241 (2 * i + 1) = 30431783623057799707 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨by decide, 39845887, by decide, segP_18⟩) (by decide) (by decide) (by decide +kernel) (by decide) segC_19.2.1
private lemma costB_19 : ∑ i ∈ Ico 7957 8376, cost 667515565537 (2 * i + 1) = 64942693100857157882 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨by decide, 39845887, by decide, segP_18⟩) (by decide) (by decide) (by decide +kernel) (by decide) segC_19.2.2
set_option maxHeartbeats 0 in
private def segC_20 : segFirst 20971520 (segSieve true 20971520 1048576 855) 1048576 = 5126836380074 ∧
    segSemi 468872968241 20971520 1048576 855 51625733002548 5323 266 = 33634157402296353445 ∧
    segSemi 667515565537 20971520 1048576 855 51625733002548 7578 379 = 71455741857876413919 := by decide +kernel
private lemma segP_20 : P 44040191 = 56752569382622 :=
  segP_step (by decide) (by decide) le_rfl (by decide +kernel) (by decide) (by decide) (by decide) segP_19 segC_20.1
private lemma costA_20 : ∑ i ∈ Ico 5323 5589, cost 468872968241 (2 * i + 1) = 33634157402296353445 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨by decide, 41943039, by decide, segP_19⟩) (by decide) (by decide) (by decide +kernel) (by decide) segC_20.2.1
private lemma costB_20 : ∑ i ∈ Ico 7578 7957, cost 667515565537 (2 * i + 1) = 71455741857876413919 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨by decide, 41943039, by decide, segP_19⟩) (by decide) (by decide) (by decide +kernel) (by decide) segC_20.2.2
set_option maxHeartbeats 0 in
private def segC_21 : segFirst 22020096 (segSieve true 22020096 1048576 874) 1048576 = 5372278794724 ∧
    segSemi 468872968241 22020096 1048576 874 56752569382622 5081 242 = 31520514589656054638 ∧
    segSemi 667515565537 22020096 1048576 874 56752569382622 7234 344 = 65076648862376928678 := by decide +kernel
private lemma segP_21 : P 46137343 = 62124848177346 :=
  segP_step (by decide) (by decide) le_rfl (by decide +kernel) (by decide) (by decide) (by decide) segP_20 segC_21.1
private lemma costA_21 : ∑ i ∈ Ico 5081 5323, cost 468872968241 (2 * i + 1) = 31520514589656054638 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨by decide, 44040191, by decide, segP_20⟩) (by decide) (by decide) (by decide +kernel) (by decide) segC_21.2.1
private lemma costB_21 : ∑ i ∈ Ico 7234 7578, cost 667515565537 (2 * i + 1) = 65076648862376928678 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨by decide, 44040191, by decide, segP_20⟩) (by decide) (by decide) (by decide +kernel) (by decide) segC_21.2.2
set_option maxHeartbeats 0 in
private def segC_22 : segFirst 23068672 (segSieve true 23068672 1048576 890) 1048576 = 5591442354198 ∧
    segSemi 468872968241 23068672 1048576 890 62124848177346 4860 221 = 31612556348411528461 ∧
    segSemi 667515565537 23068672 1048576 890 62124848177346 6919 315 = 55977384584651786601 := by decide +kernel
private lemma segP_22 : P 48234495 = 67716290531544 :=
  segP_step (by decide) (by decide) le_rfl (by decide +kernel) (by decide) (by decide) (by decide) segP_21 segC_22.1
private lemma costA_22 : ∑ i ∈ Ico 4860 5081, cost 468872968241 (2 * i + 1) = 31612556348411528461 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨by decide, 46137343, by decide, segP_21⟩) (by decide) (by decide) (by decide +kernel) (by decide) segC_22.2.1
private lemma costB_22 : ∑ i ∈ Ico 6919 7234, cost 667515565537 (2 * i + 1) = 55977384584651786601 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨by decide, 46137343, by decide, segP_21⟩) (by decide) (by decide) (by decide +kernel) (by decide) segC_22.2.2
set_option maxHeartbeats 0 in
private def segC_23 : segFirst 24117248 (segSieve true 24117248 1048576 909) 1048576 = 5840413628232 ∧
    segSemi 468872968241 24117248 1048576 909 67716290531544 4658 202 = 30934102652856011020 ∧
    segSemi 667515565537 24117248 1048576 909 67716290531544 6631 288 = 56359560510924056954 := by decide +kernel
private lemma segP_23 : P 50331647 = 73556704159776 :=
  segP_step (by decide) (by decide) le_rfl (by decide +kernel) (by decide) (by decide) (by decide) segP_22 segC_23.1
private lemma costA_23 : ∑ i ∈ Ico 4658 4860, cost 468872968241 (2 * i + 1) = 30934102652856011020 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨by decide, 48234495, by decide, segP_22⟩) (by decide) (by decide) (by decide +kernel) (by decide) segC_23.2.1
private lemma costB_23 : ∑ i ∈ Ico 6631 6919, cost 667515565537 (2 * i + 1) = 56359560510924056954 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨by decide, 48234495, by decide, segP_22⟩) (by decide) (by decide) (by decide +kernel) (by decide) segC_23.2.2
set_option maxHeartbeats 0 in
private def segC_24 : segFirst 25165824 (segSieve true 25165824 1048576 925) 1048576 = 6067778966963 ∧
    segSemi 468872968241 25165824 1048576 925 73556704159776 4472 186 = 27942848253146640098 ∧
    segSemi 667515565537 25165824 1048576 925 73556704159776 6366 265 = 56667903110409976802 := by decide +kernel
private lemma segP_24 : P 52428799 = 79624483126739 :=
  segP_step (by decide) (by decide) le_rfl (by decide +kernel) (by decide) (by decide) (by decide) segP_23 segC_24.1
private lemma costA_24 : ∑ i ∈ Ico 4472 4658, cost 468872968241 (2 * i + 1) = 27942848253146640098 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨by decide, 50331647, by decide, segP_23⟩) (by decide) (by decide) (by decide +kernel) (by decide) segC_24.2.1
private lemma costB_24 : ∑ i ∈ Ico 6366 6631, cost 667515565537 (2 * i + 1) = 56667903110409976802 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨by decide, 50331647, by decide, segP_23⟩) (by decide) (by decide) (by decide +kernel) (by decide) segC_24.2.2
set_option maxHeartbeats 0 in
private def segC_25 : segFirst 26214400 (segSieve true 26214400 1048576 938) 1048576 = 6293591855840 ∧
    segSemi 468872968241 26214400 1048576 938 79624483126739 4401 71 = 12206396104225397940 ∧
    segSemi 667515565537 26214400 1048576 938 79624483126739 6121 245 = 57820479118853625721 := by decide +kernel
private lemma segP_25 : P 54525951 = 85918074982579 :=
  segP_step (by decide) (by decide) le_rfl (by decide +kernel) (by decide) (by decide) (by decide) segP_24 segC_25.1
private lemma costA_25 : ∑ i ∈ Ico 4401 4472, cost 468872968241 (2 * i + 1) = 12206396104225397940 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨by decide, 52428799, by decide, segP_24⟩) (by decide) (by decide) (by decide +kernel) (by decide) segC_25.2.1
private lemma costB_25 : ∑ i ∈ Ico 6121 6366, cost 667515565537 (2 * i + 1) = 57820479118853625721 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨by decide, 52428799, by decide, segP_24⟩) (by decide) (by decide) (by decide +kernel) (by decide) segC_25.2.2
set_option maxHeartbeats 0 in
private def segC_26 : segFirst 27262976 (segSieve true 27262976 1048576 953) 1048576 = 6537772080647 ∧
    segSemi 667515565537 27262976 1048576 953 85918074982579 5894 227 = 54649776177690390833 := by decide +kernel
private lemma segP_26 : P 56623103 = 92455847063226 :=
  segP_step (by decide) (by decide) le_rfl (by decide +kernel) (by decide) (by decide) (by decide) segP_25 segC_26.1
private lemma costB_26 : ∑ i ∈ Ico 5894 6121, cost 667515565537 (2 * i + 1) = 54649776177690390833 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨by decide, 54525951, by decide, segP_25⟩) (by decide) (by decide) (by decide +kernel) (by decide) segC_26.2
set_option maxHeartbeats 0 in
private def segC_27 : segFirst 28311552 (segSieve true 28311552 1048576 971) 1048576 = 6771138669225 ∧
    segSemi 667515565537 28311552 1048576 971 92455847063226 5684 210 = 44377742861824763045 := by decide +kernel
private lemma segP_27 : P 58720255 = 99226985732451 :=
  segP_step (by decide) (by decide) le_rfl (by decide +kernel) (by decide) (by decide) (by decide) segP_26 segC_27.1
private lemma costB_27 : ∑ i ∈ Ico 5684 5894, cost 667515565537 (2 * i + 1) = 44377742861824763045 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨by decide, 56623103, by decide, segP_26⟩) (by decide) (by decide) (by decide +kernel) (by decide) segC_27.2
set_option maxHeartbeats 0 in
private def segC_28 : segFirst 29360128 (segSieve true 29360128 1048576 987) 1048576 = 7001161383113 ∧
    segSemi 667515565537 29360128 1048576 987 99226985732451 5488 196 = 45874760638428340799 := by decide +kernel
private lemma segP_28 : P 60817407 = 106228147115564 :=
  segP_step (by decide) (by decide) le_rfl (by decide +kernel) (by decide) (by decide) (by decide) segP_27 segC_28.1
private lemma costB_28 : ∑ i ∈ Ico 5488 5684, cost 667515565537 (2 * i + 1) = 45874760638428340799 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨by decide, 58720255, by decide, segP_27⟩) (by decide) (by decide) (by decide +kernel) (by decide) segC_28.2
set_option maxHeartbeats 0 in
private def segC_29 : segFirst 30408704 (segSieve true 30408704 1048576 1001) 1048576 = 7225174167139 ∧
    segSemi 667515565537 30408704 1048576 1001 106228147115564 5305 183 = 45033245751106722579 := by decide +kernel
private lemma segP_29 : P 62914559 = 113453321282703 :=
  segP_step (by decide) (by decide) le_rfl (by decide +kernel) (by decide) (by decide) (by decide) segP_28 segC_29.1
private lemma costB_29 : ∑ i ∈ Ico 5305 5488, cost 667515565537 (2 * i + 1) = 45033245751106722579 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨by decide, 60817407, by decide, segP_28⟩) (by decide) (by decide) (by decide +kernel) (by decide) segC_29.2
set_option maxHeartbeats 0 in
private def segC_30 : segFirst 31457280 (segSieve true 31457280 1048576 1013) 1048576 = 7459051819905 ∧
    segSemi 667515565537 31457280 1048576 1013 113453321282703 5134 171 = 42812724268522806535 := by decide +kernel
private lemma segP_30 : P 65011711 = 120912373102608 :=
  segP_step (by decide) (by decide) le_rfl (by decide +kernel) (by decide) (by decide) (by decide) segP_29 segC_30.1
private lemma costB_30 : ∑ i ∈ Ico 5134 5305, cost 667515565537 (2 * i + 1) = 42812724268522806535 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨by decide, 62914559, by decide, segP_29⟩) (by decide) (by decide) (by decide +kernel) (by decide) segC_30.2
set_option maxHeartbeats 0 in
private def segC_31 : segFirst 32505856 (segSieve true 32505856 1048576 1028) 1048576 = 7703541537016 ∧
    segSemi 667515565537 32505856 1048576 1028 120912373102608 4973 161 = 41524109466746744190 := by decide +kernel
private lemma segP_31 : P 67108863 = 128615914639624 :=
  segP_step (by decide) (by decide) le_rfl (by decide +kernel) (by decide) (by decide) (by decide) segP_30 segC_31.1
private lemma costB_31 : ∑ i ∈ Ico 4973 5134, cost 667515565537 (2 * i + 1) = 41524109466746744190 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨by decide, 65011711, by decide, segP_30⟩) (by decide) (by decide) (by decide +kernel) (by decide) segC_31.2
set_option maxHeartbeats 0 in
private def segC_32 : segFirst 33554432 (segSieve true 33554432 1048576 1044) 1048576 = 7922049452324 ∧
    segSemi 667515565537 33554432 1048576 1044 128615914639624 4823 150 = 45409159256763505555 := by decide +kernel
private lemma segP_32 : P 69206015 = 136537964091948 :=
  segP_step (by decide) (by decide) le_rfl (by decide +kernel) (by decide) (by decide) (by decide) segP_31 segC_32.1
private lemma costB_32 : ∑ i ∈ Ico 4823 4973, cost 667515565537 (2 * i + 1) = 45409159256763505555 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨by decide, 67108863, by decide, segP_31⟩) (by decide) (by decide) (by decide +kernel) (by decide) segC_32.2
set_option maxHeartbeats 0 in
private def segC_33 : segFirst 34603008 (segSieve true 34603008 1048576 1056) 1048576 = 8157001718458 ∧
    segSemi 667515565537 34603008 1048576 1056 136537964091948 4681 142 = 44102328476561967401 := by decide +kernel
private lemma segP_33 : P 71303167 = 144694965810406 :=
  segP_step (by decide) (by decide) le_rfl (by decide +kernel) (by decide) (by decide) (by decide) segP_32 segC_33.1
private lemma costB_33 : ∑ i ∈ Ico 4681 4823, cost 667515565537 (2 * i + 1) = 44102328476561967401 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨by decide, 69206015, by decide, segP_32⟩) (by decide) (by decide) (by decide +kernel) (by decide) segC_33.2
set_option maxHeartbeats 0 in
private def segC_34 : segFirst 35651584 (segSieve true 35651584 1048576 1067) 1048576 = 8391843674624 ∧
    segSemi 667515565537 35651584 1048576 1067 144694965810406 4547 134 = 41192212730221934646 := by decide +kernel
private lemma segP_34 : P 73400319 = 153086809485030 :=
  segP_step (by decide) (by decide) le_rfl (by decide +kernel) (by decide) (by decide) (by decide) segP_33 segC_34.1
private lemma costB_34 : ∑ i ∈ Ico 4547 4681, cost 667515565537 (2 * i + 1) = 41192212730221934646 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨by decide, 71303167, by decide, segP_33⟩) (by decide) (by decide) (by decide +kernel) (by decide) segC_34.2
set_option maxHeartbeats 0 in
private def segC_35 : segFirst 36700160 (segSieve true 36700160 1048576 1081) 1048576 = 8612253708597 ∧
    segSemi 667515565537 36700160 1048576 1081 153086809485030 4421 126 = 36672084336143035964 := by decide +kernel
private lemma segP_35 : P 75497471 = 161699063193627 :=
  segP_step (by decide) (by decide) le_rfl (by decide +kernel) (by decide) (by decide) (by decide) segP_34 segC_35.1
private lemma costB_35 : ∑ i ∈ Ico 4421 4547, cost 667515565537 (2 * i + 1) = 36672084336143035964 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨by decide, 73400319, by decide, segP_34⟩) (by decide) (by decide) (by decide +kernel) (by decide) segC_35.2
set_option maxHeartbeats 0 in
private def segC_36 : segSemi 667515565537 37748736 200000 1085 161699063193627 4401 20 = 10028220916401489756 := by decide +kernel
private lemma costB_36 : ∑ i ∈ Ico 4401 4421, cost 667515565537 (2 * i + 1) = 10028220916401489756 :=
  segSemi_ok (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨by decide, 75497471, by decide, segP_35⟩) (by decide) (by decide) (by decide +kernel) (by decide) segC_36
private lemma costA_tail : ∑ i ∈ Ico 342371 409600, cost 468872968241 (2 * i + 1) = 0 :=
  cost_tail_zero (by decide)
private lemma costB_tail : ∑ i ∈ Ico 408508 409600, cost 667515565537 (2 * i + 1) = 0 :=
  cost_tail_zero (by decide)

private lemma semiA_acc_1 : ∑ i ∈ Ico 4401 4658, cost 468872968241 (2 * i + 1) = 40149244357372038038 :=
  sum_ico_combine (by decide) (by decide) (by decide) costA_25 costA_24
private lemma semiA_acc_2 : ∑ i ∈ Ico 4401 4860, cost 468872968241 (2 * i + 1) = 71083347010228049058 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiA_acc_1 costA_23
private lemma semiA_acc_3 : ∑ i ∈ Ico 4401 5081, cost 468872968241 (2 * i + 1) = 102695903358639577519 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiA_acc_2 costA_22
private lemma semiA_acc_4 : ∑ i ∈ Ico 4401 5323, cost 468872968241 (2 * i + 1) = 134216417948295632157 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiA_acc_3 costA_21
private lemma semiA_acc_5 : ∑ i ∈ Ico 4401 5589, cost 468872968241 (2 * i + 1) = 167850575350591985602 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiA_acc_4 costA_20
private lemma semiA_acc_6 : ∑ i ∈ Ico 4401 5884, cost 468872968241 (2 * i + 1) = 198282358973649785309 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiA_acc_5 costA_19
private lemma semiA_acc_7 : ∑ i ∈ Ico 4401 6210, cost 468872968241 (2 * i + 1) = 237455952343010352928 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiA_acc_6 costA_18
private lemma semiA_acc_8 : ∑ i ∈ Ico 4401 6576, cost 468872968241 (2 * i + 1) = 279197142193560388993 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiA_acc_7 costA_17
private lemma semiA_acc_9 : ∑ i ∈ Ico 4401 6987, cost 468872968241 (2 * i + 1) = 320557974242469073783 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiA_acc_8 costA_16
private lemma semiA_acc_10 : ∑ i ∈ Ico 4401 7453, cost 468872968241 (2 * i + 1) = 364015071377047534326 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiA_acc_9 costA_15
private lemma semiA_acc_11 : ∑ i ∈ Ico 4401 7985, cost 468872968241 (2 * i + 1) = 412151087639652110572 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiA_acc_10 costA_14
private lemma semiA_acc_12 : ∑ i ∈ Ico 4401 8599, cost 468872968241 (2 * i + 1) = 460352448281063988314 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiA_acc_11 costA_13
private lemma semiA_acc_13 : ∑ i ∈ Ico 4401 9316, cost 468872968241 (2 * i + 1) = 515575904580191305296 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiA_acc_12 costA_12
private lemma semiA_acc_14 : ∑ i ∈ Ico 4401 10163, cost 468872968241 (2 * i + 1) = 572014616895901774828 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiA_acc_13 costA_11
private lemma semiA_acc_15 : ∑ i ∈ Ico 4401 11179, cost 468872968241 (2 * i + 1) = 637407633810709006649 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiA_acc_14 costA_10
private lemma semiA_acc_16 : ∑ i ∈ Ico 4401 12421, cost 468872968241 (2 * i + 1) = 707307621685572666510 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiA_acc_15 costA_9
private lemma semiA_acc_17 : ∑ i ∈ Ico 4401 13974, cost 468872968241 (2 * i + 1) = 785644431975972386031 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiA_acc_16 costA_8
private lemma semiA_acc_18 : ∑ i ∈ Ico 4401 15970, cost 468872968241 (2 * i + 1) = 872051512871490455005 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiA_acc_17 costA_7
private lemma semiA_acc_19 : ∑ i ∈ Ico 4401 18631, cost 468872968241 (2 * i + 1) = 976022398941709774183 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiA_acc_18 costA_6
private lemma semiA_acc_20 : ∑ i ∈ Ico 4401 22358, cost 468872968241 (2 * i + 1) = 1095907629806560763580 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiA_acc_19 costA_5
private lemma semiA_acc_21 : ∑ i ∈ Ico 4401 27947, cost 468872968241 (2 * i + 1) = 1240426475080432505627 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiA_acc_20 costA_4
private lemma semiA_acc_22 : ∑ i ∈ Ico 4401 37263, cost 468872968241 (2 * i + 1) = 1426939567360867737312 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiA_acc_21 costA_3
private lemma semiA_acc_23 : ∑ i ∈ Ico 4401 55894, cost 468872968241 (2 * i + 1) = 1687441938721320065953 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiA_acc_22 costA_2
private lemma semiA_acc_24 : ∑ i ∈ Ico 4401 83841, cost 468872968241 (2 * i + 1) = 1945941393334370927472 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiA_acc_23 costA_1_0
private lemma semiA_acc_25 : ∑ i ∈ Ico 4401 111788, cost 468872968241 (2 * i + 1) = 2127657903862546819725 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiA_acc_24 costA_1_1
private lemma semiA_acc_26 : ∑ i ∈ Ico 4401 150218, cost 468872968241 (2 * i + 1) = 2309350655374684568181 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiA_acc_25 costA_0_0
private lemma semiA_acc_27 : ∑ i ∈ Ico 4401 188649, cost 468872968241 (2 * i + 1) = 2444532458073383054543 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiA_acc_26 costA_0_1
private lemma semiA_acc_28 : ∑ i ∈ Ico 4401 227079, cost 468872968241 (2 * i + 1) = 2544373442058371297678 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiA_acc_27 costA_0_2
private lemma semiA_acc_29 : ∑ i ∈ Ico 4401 265510, cost 468872968241 (2 * i + 1) = 2615560941737225377296 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiA_acc_28 costA_0_3
private lemma semiA_acc_30 : ∑ i ∈ Ico 4401 303940, cost 468872968241 (2 * i + 1) = 2658737582207975387037 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiA_acc_29 costA_0_4
private lemma semiA_acc_31 : ∑ i ∈ Ico 4401 342371, cost 468872968241 (2 * i + 1) = 2673552966779212574537 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiA_acc_30 costA_0_5
private lemma semiA_all : ∑ i ∈ Ico 4401 409600, cost 468872968241 (2 * i + 1) = 2673552966779212574537 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiA_acc_31 costA_tail

private lemma semiB_acc_1 : ∑ i ∈ Ico 4401 4547, cost 667515565537 (2 * i + 1) = 46700305252544525720 :=
  sum_ico_combine (by decide) (by decide) (by decide) costB_36 costB_35
private lemma semiB_acc_2 : ∑ i ∈ Ico 4401 4681, cost 667515565537 (2 * i + 1) = 87892517982766460366 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiB_acc_1 costB_34
private lemma semiB_acc_3 : ∑ i ∈ Ico 4401 4823, cost 667515565537 (2 * i + 1) = 131994846459328427767 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiB_acc_2 costB_33
private lemma semiB_acc_4 : ∑ i ∈ Ico 4401 4973, cost 667515565537 (2 * i + 1) = 177404005716091933322 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiB_acc_3 costB_32
private lemma semiB_acc_5 : ∑ i ∈ Ico 4401 5134, cost 667515565537 (2 * i + 1) = 218928115182838677512 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiB_acc_4 costB_31
private lemma semiB_acc_6 : ∑ i ∈ Ico 4401 5305, cost 667515565537 (2 * i + 1) = 261740839451361484047 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiB_acc_5 costB_30
private lemma semiB_acc_7 : ∑ i ∈ Ico 4401 5488, cost 667515565537 (2 * i + 1) = 306774085202468206626 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiB_acc_6 costB_29
private lemma semiB_acc_8 : ∑ i ∈ Ico 4401 5684, cost 667515565537 (2 * i + 1) = 352648845840896547425 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiB_acc_7 costB_28
private lemma semiB_acc_9 : ∑ i ∈ Ico 4401 5894, cost 667515565537 (2 * i + 1) = 397026588702721310470 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiB_acc_8 costB_27
private lemma semiB_acc_10 : ∑ i ∈ Ico 4401 6121, cost 667515565537 (2 * i + 1) = 451676364880411701303 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiB_acc_9 costB_26
private lemma semiB_acc_11 : ∑ i ∈ Ico 4401 6366, cost 667515565537 (2 * i + 1) = 509496843999265327024 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiB_acc_10 costB_25
private lemma semiB_acc_12 : ∑ i ∈ Ico 4401 6631, cost 667515565537 (2 * i + 1) = 566164747109675303826 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiB_acc_11 costB_24
private lemma semiB_acc_13 : ∑ i ∈ Ico 4401 6919, cost 667515565537 (2 * i + 1) = 622524307620599360780 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiB_acc_12 costB_23
private lemma semiB_acc_14 : ∑ i ∈ Ico 4401 7234, cost 667515565537 (2 * i + 1) = 678501692205251147381 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiB_acc_13 costB_22
private lemma semiB_acc_15 : ∑ i ∈ Ico 4401 7578, cost 667515565537 (2 * i + 1) = 743578341067628076059 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiB_acc_14 costB_21
private lemma semiB_acc_16 : ∑ i ∈ Ico 4401 7957, cost 667515565537 (2 * i + 1) = 815034082925504489978 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiB_acc_15 costB_20
private lemma semiB_acc_17 : ∑ i ∈ Ico 4401 8376, cost 667515565537 (2 * i + 1) = 879976776026361647860 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiB_acc_16 costB_19
private lemma semiB_acc_18 : ∑ i ∈ Ico 4401 8842, cost 667515565537 (2 * i + 1) = 953169984716917480051 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiB_acc_17 costB_18
private lemma semiB_acc_19 : ∑ i ∈ Ico 4401 9362, cost 667515565537 (2 * i + 1) = 1029224512770720251633 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiB_acc_18 costB_17
private lemma semiB_acc_20 : ∑ i ∈ Ico 4401 9947, cost 667515565537 (2 * i + 1) = 1106534133493531377586 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiB_acc_19 costB_16
private lemma semiB_acc_21 : ∑ i ∈ Ico 4401 10610, cost 667515565537 (2 * i + 1) = 1193764345461167614090 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiB_acc_20 costB_15
private lemma semiB_acc_22 : ∑ i ∈ Ico 4401 11368, cost 667515565537 (2 * i + 1) = 1287807898800396692743 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiB_acc_21 costB_14
private lemma semiB_acc_23 : ∑ i ∈ Ico 4401 12242, cost 667515565537 (2 * i + 1) = 1388205675963405699502 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiB_acc_22 costB_13
private lemma semiB_acc_24 : ∑ i ∈ Ico 4401 13262, cost 667515565537 (2 * i + 1) = 1490939260312455057615 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiB_acc_23 costB_12
private lemma semiB_acc_25 : ∑ i ∈ Ico 4401 14468, cost 667515565537 (2 * i + 1) = 1606914150185548642370 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiB_acc_24 costB_11
private lemma semiB_acc_26 : ∑ i ∈ Ico 4401 15915, cost 667515565537 (2 * i + 1) = 1727729097366147685184 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiB_acc_25 costB_10
private lemma semiB_acc_27 : ∑ i ∈ Ico 4401 17683, cost 667515565537 (2 * i + 1) = 1869164146282371160822 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiB_acc_26 costB_9
private lemma semiB_acc_28 : ∑ i ∈ Ico 4401 19894, cost 667515565537 (2 * i + 1) = 2021046187709697243679 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiB_acc_27 costB_8
private lemma semiB_acc_29 : ∑ i ∈ Ico 4401 22735, cost 667515565537 (2 * i + 1) = 2194906590836352421985 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiB_acc_28 costB_7
private lemma semiB_acc_30 : ∑ i ∈ Ico 4401 26525, cost 667515565537 (2 * i + 1) = 2393392668234406220995 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiB_acc_29 costB_6
private lemma semiB_acc_31 : ∑ i ∈ Ico 4401 31830, cost 667515565537 (2 * i + 1) = 2629701019432181804480 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiB_acc_30 costB_5
private lemma semiB_acc_32 : ∑ i ∈ Ico 4401 39787, cost 667515565537 (2 * i + 1) = 2913535390723468962447 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiB_acc_31 costB_4
private lemma semiB_acc_33 : ∑ i ∈ Ico 4401 53049, cost 667515565537 (2 * i + 1) = 3280213425083285477956 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiB_acc_32 costB_3
private lemma semiB_acc_34 : ∑ i ∈ Ico 4401 79574, cost 667515565537 (2 * i + 1) = 3792930201692059331047 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiB_acc_33 costB_2
private lemma semiB_acc_35 : ∑ i ∈ Ico 4401 119361, cost 667515565537 (2 * i + 1) = 4299918854463751461563 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiB_acc_34 costB_1_0
private lemma semiB_acc_36 : ∑ i ∈ Ico 4401 159148, cost 667515565537 (2 * i + 1) = 4654676958669176671207 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiB_acc_35 costB_1_1
private lemma semiB_acc_37 : ∑ i ∈ Ico 4401 200708, cost 667515565537 (2 * i + 1) = 4932493187351628200346 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiB_acc_36 costB_0_0
private lemma semiB_acc_38 : ∑ i ∈ Ico 4401 242268, cost 667515565537 (2 * i + 1) = 5145211576847416396686 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiB_acc_37 costB_0_1
private lemma semiB_acc_39 : ∑ i ∈ Ico 4401 283828, cost 667515565537 (2 * i + 1) = 5305804419394388031581 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiB_acc_38 costB_0_2
private lemma semiB_acc_40 : ∑ i ∈ Ico 4401 325388, cost 667515565537 (2 * i + 1) = 5421159731290714122665 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiB_acc_39 costB_0_3
private lemma semiB_acc_41 : ∑ i ∈ Ico 4401 366948, cost 667515565537 (2 * i + 1) = 5491921310361380974843 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiB_acc_40 costB_0_4
private lemma semiB_acc_42 : ∑ i ∈ Ico 4401 408508, cost 667515565537 (2 * i + 1) = 5516139983145836899846 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiB_acc_41 costB_0_5
private lemma semiB_all : ∑ i ∈ Ico 4401 409600, cost 667515565537 (2 * i + 1) = 5516139983145836899846 :=
  sum_ico_combine (by decide) (by decide) (by decide) semiB_acc_42 costB_tail


theorem sumA : P 468872968241 = 4169395490114624428834 :=
  certify 468872968241 13363154617692706529168 9036942788946446849799 2516736628147572845769
    2673552966779212574537 4169395490114624428834 (by decide) (by decide) litA linA_all fromA24 semiA_all (by decide)

theorem sumB : P 667515565537 = 8338790980229248857668 :=
  certify 667515565537 27084536033985482273118 18316362569669873101824 5086757499059472107987
    5516139983145836899846 8338790980229248857668 (by decide) (by decide) litB linB_all fromB24 semiB_all (by decide)

end Resta

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a309655.main) :=
  Resta.refute Resta.sumA Resta.sumB
