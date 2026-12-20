import TorusBase
import Mathlib.Data.Nat.Prime.Int

/-!
A local obstruction to collinearity. We work with integer lifts of differences.
This avoids assuming that a zero determinant over a residue ring implies
collinearity. We only use the implication from a line to an exact equality.
-/
namespace Torus.Digits

def Flat (m n : ℤ) (A B C : Point) : Prop :=
  ∃ X Y Z W : ℤ, X ≡ B.1 - A.1 [ZMOD m] ∧ Y ≡ B.2 - A.2 [ZMOD n] ∧
    Z ≡ C.1 - A.1 [ZMOD m] ∧ W ≡ C.2 - A.2 [ZMOD n] ∧ X*W = Y*Z

variable {m n : ℤ} {A B C : Point}

theorem Flat.swap (h : Flat m n A B C) : Flat m n A C B := by
  obtain ⟨X,Y,Z,W,hx,hy,hz,hw,e⟩ := h
  exact ⟨Z,W,X,Y,hz,hw,hx,hy, by rw [mul_comm, ← e, mul_comm]⟩

theorem Flat.rotate (h : Flat m n A B C) : Flat m n B C A := by
  obtain ⟨X,Y,Z,W,hx,hy,hz,hw,e⟩ := h
  refine ⟨Z-X,W-Y,-X,-Y,?_,?_,?_,?_,by linear_combination e⟩
  · simpa only [sub_sub_sub_cancel_right] using hz.sub hx
  · simpa only [sub_sub_sub_cancel_right] using hw.sub hy
  · simpa using hx.neg
  · simpa using hy.neg

private theorem divide {u k x : ℤ} (hu : u ≠ 0) (h : x ≡ u*k [ZMOD u*m]) :
    ∃ t, x = u*t ∧ t ≡ k [ZMOD m] := by
  have hx : u ∣ x := (h.of_mul_right m).dvd_iff.mpr (dvd_mul_right _ _)
  obtain ⟨t, rfl⟩ := hx
  exact ⟨t,rfl,Int.ModEq.mul_left_cancel' hu h⟩

theorem shrink {u v : ℤ} (hu : u ≠ 0) (hv : v ≠ 0)
    {A' B' C' : Point} (h : Flat (u*m) (v*n) A B C)
    (ex : B.1-A.1 = u*(B'.1-A'.1)) (ey : B.2-A.2 = v*(B'.2-A'.2))
    (ez : C.1-A.1 = u*(C'.1-A'.1)) (ew : C.2-A.2 = v*(C'.2-A'.2)) :
    Flat m n A' B' C' := by
  obtain ⟨X,Y,Z,W,hx,hy,hz,hw,e⟩ := h
  rw [ex] at hx
  rw [ey] at hy
  rw [ez] at hz
  rw [ew] at hw
  obtain ⟨x,rfl,hx'⟩ := divide hu hx
  obtain ⟨y,rfl,hy'⟩ := divide hv hy
  obtain ⟨z,rfl,hz'⟩ := divide hu hz
  obtain ⟨w,rfl,hw'⟩ := divide hv hw
  refine ⟨x,y,z,w,hx',hy',hz',hw',?_⟩
  apply mul_left_cancel₀ (mul_ne_zero hu hv)
  linear_combination e

variable {p a b k x y z : ℕ}

def stride (p : ℕ) := if p = 2 then 2 else 3

def digit (p d : ℕ) : ℤ := ↑(d^2 % p) + (p:ℤ)*d

def encode (p : ℕ) : ℕ → ℕ → ℤ
  | 0, _ => 0
  | a+1, x => digit p (x % p) + (p:ℤ)^stride p * encode p a (x / p)

def pt (p a x : ℕ) : Point := (x, encode p a x)

theorem low {u v q : ℤ} : u + q*v ≡ u [ZMOD q] := by
  rw [Int.modEq_iff_dvd, sub_add_cancel_left]
  simp

theorem low_dvd {u v q r : ℤ} (d : r ∣ q) : u + q*v ≡ u [ZMOD r] :=
  Int.ModEq.of_dvd d low

theorem diff_digit (h : x % p = y % p) :
    (x:ℤ) - y = (p:ℤ) * (↑(x/p) - (↑(y/p):ℤ)) := by
  have ex : (↑(x%p):ℤ) + (p:ℤ)*(↑(x/p):ℤ) = x := by exact_mod_cast Nat.mod_add_div x p
  have ey : (↑(y%p):ℤ) + (p:ℤ)*(↑(y/p):ℤ) = y := by exact_mod_cast Nat.mod_add_div y p
  rw [h] at ex
  linear_combination ey - ex

theorem diff_encode (h : x % p = y % p) :
    encode p (a+1) x - encode p (a+1) y =
      (p:ℤ)^stride p * (encode p a (x/p) - encode p a (y/p)) := by
  rw [encode, encode, h, mul_sub, add_sub_add_left_eq_sub]

theorem mod_nat {p k x y : ℕ} : ((p:ℤ)^k ∣ (x:ℤ)-y) ↔ y ≡ x [MOD p^k] := by
  rw [← Int.modEq_iff_dvd, ← Int.natCast_pow, Int.natCast_modEq_iff]

/-- A common prefix of k low digits becomes a prefix of stride*k low digits. -/
theorem shared (h : (p:ℤ)^k ∣ (x:ℤ)-y) :
    (p:ℤ)^(stride p * k) ∣ encode p a x - encode p a y := by
  induction k generalizing a x y with
  | zero => simp
  | succ k ih =>
    cases a with
    | zero => simp [encode]
    | succ a =>
      have eq : x%p = y%p := ((mod_nat.mp h).symm.of_dvd (dvd_pow_self p (Nat.succ_ne_zero k)))
      have ed : y/p ≡ x/p [MOD p^k] := by
        have hh : y % (p*p^k) = x % (p*p^k) := by
          rw [← pow_succ']; exact mod_nat.mp h
        have ht := congrArg (· / p) hh
        simpa only [Nat.mod_mul_right_div_self, Nat.ModEq] using ht
      rw [diff_encode eq, Nat.mul_succ, Nat.add_comm, pow_add]
      exact mul_dvd_mul_left _ (ih (a := a) (mod_nat.mpr ed))




/-- If one difference has a much deeper second coordinate, a common
direction forces every digit of its first coordinate to vanish. -/
theorem exclude {s T : ℕ} (hp : Nat.Prime p) (hs : s ≤ a) (ht : T ≤ b)
    (start : (p:ℤ)^s ∣ B.1-A.1) (stop : ¬ (p:ℤ)^a ∣ B.1-A.1)
    (far : ¬ (p:ℤ)^T ∣ C.2-A.2)
    (near : ∀ i, s ≤ i → i < a → (p:ℤ)^i ∣ B.1-A.1 →
      i+T ≤ b ∧ (p:ℤ)^(i+T) ∣ B.2-A.2) :
    ¬Flat ((p:ℤ)^a) ((p:ℤ)^b) A B C := by
  rintro ⟨X,Y,Z,W,hx,hy,_,hw,e⟩
  have hw' : ¬ (p:ℤ)^T ∣ W := fun d => far ((hw.of_dvd (pow_dvd_pow _ ht)).dvd_iff.mp d)
  have step (i : ℕ) (hi : s ≤ i) (hia : i < a) (d : (p:ℤ)^i ∣ X) :
      (p:ℤ)^(i+1) ∣ X := by
    obtain ⟨bound, dy⟩ := near i hi hia ((hx.of_dvd (pow_dvd_pow _ hia.le)).dvd_iff.mp d)
    have prod : (p:ℤ)^(i+T) ∣ X*W := by
      rw [e]
      exact dvd_mul_of_dvd_left ((hy.of_dvd (pow_dvd_pow _ bound)).dvd_iff.mpr dy) _
    obtain ⟨q,rfl⟩ := d
    rw [pow_add, mul_assoc] at prod
    have div := (mul_dvd_mul_iff_left (pow_ne_zero i (Int.natCast_ne_zero.mpr hp.ne_zero))).mp prod
    have hq : (p:ℤ) ∣ q := by
      by_contra hn
      exact hw' ((Nat.prime_iff_prime_int.mp hp).pow_dvd_of_dvd_mul_left T hn div)
    rw [pow_succ]
    exact mul_dvd_mul_left _ hq
  have all (i : ℕ) (hi : s ≤ i) (hia : i ≤ a) : (p:ℤ)^i ∣ X := by
    induction i, hi using Nat.le_induction with
    | base => exact (hx.of_dvd (pow_dvd_pow _ hs)).dvd_iff.mpr start
    | succ i hi ih => exact step i hi hia (ih (by omega))
  exact stop (hx.dvd_iff.mp (all a hs le_rfl))

theorem digit_mod (p x : ℕ) :
    digit p (x%p) ≡ (x:ℤ)^2 [ZMOD p] := by
  unfold digit
  apply Int.ModEq.trans low
  rw [← Int.natCast_pow, Int.natCast_modEq_iff]
  exact (show ((x%p)^2 % p) ≡ (x%p)^2 [MOD p] from Nat.mod_mod _ _).trans
    ((show x % p ≡ x [MOD p] from Nat.mod_mod _ _).pow 2)

theorem one_digit {a : ℕ} (p x : ℕ) :
    encode p (a+1) x ≡ (x:ℤ)^2 [ZMOD p] := by
  rw [encode]
  exact (low_dvd (dvd_pow_self _ (show stride p ≠ 0 by unfold stride; split <;> decide))).trans
    (digit_mod p x)

theorem separates (hp : Nat.Prime p) (d : x%p ≠ y%p) :
    ¬ (p:ℤ)^(stride p-1) ∣ encode p (a+1) x - encode p (a+1) y := by
  intro he
  rw [← Int.modEq_iff_dvd, encode, encode] at he
  have hd : digit p (y%p) ≡ digit p (x%p) [ZMOD (p:ℤ)^(stride p-1)] :=
    (low_dvd (pow_dvd_pow _ (Nat.sub_le (stride p) 1))).symm.trans
      (he.trans (low_dvd (pow_dvd_pow _ (Nat.sub_le (stride p) 1))))
  by_cases h : p = 2
  · subst p
    have hx : x%2 = 0 ∨ x%2 = 1 := by omega
    have hy : y%2 = 0 ∨ y%2 = 1 := by omega
    rcases hx with hx | hx <;> rcases hy with hy | hy <;>
      rw [hx, hy] at hd <;> first | omega | revert hd; decide
  · have nat (u : ℕ) : digit p (u%p) = ↑((u%p)^2%p + p*(u%p)) := by
      simp [digit]
    rw [nat, nat, show stride p-1 = 2 by simp [stride,h], ← Int.natCast_pow,
      Int.natCast_modEq_iff] at hd
    have small (u : ℕ) : (u%p)^2%p + p*(u%p) < p^2 := by
      have hh := Nat.mul_le_mul_left p (Nat.succ_le_of_lt (Nat.mod_lt u hp.pos))
      rw [Nat.mul_succ] at hh
      rw [pow_two p]
      have := Nat.mod_lt ((u%p)^2) hp.pos
      omega
    have eq := hd.eq_of_lt_of_lt (small y) (small x)
    have lower := congrArg (· % p) eq
    simp only [Nat.add_mul_mod_self_left, Nat.mod_mod] at lower
    have ee := Nat.add_left_cancel (lower ▸ eq : (x%p)^2 % p + p*(y%p) = (x%p)^2 % p + p*(x%p))
    exact d (Nat.eq_of_mul_eq_mul_left hp.pos ee).symm

theorem distinct_low (hp : Nat.Prime p) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (dxy : x%p ≠ y%p) (dxz : x%p ≠ z%p) (dyz : y%p ≠ z%p) :
    ¬Flat ((p:ℤ)^a) ((p:ℤ)^b) (pt p a x) (pt p a y) (pt p a z) := by
  rintro ⟨X,Y,Z,W,hx,hy,hz,hw,e⟩
  have ha' := dvd_pow_self (p:ℤ) (show a ≠ 0 by omega)
  have hb' := dvd_pow_self (p:ℤ) (show b ≠ 0 by omega)
  cases a with
  | zero => omega
  | succ a =>
    have hy' := (hy.of_dvd hb').trans ((one_digit (a:=a) p y).sub (one_digit p x))
    have hw' := (hw.of_dvd hb').trans ((one_digit (a:=a) p z).sub (one_digit p x))
    have det := ((hx.of_dvd ha').mul hw').sub (hy'.mul (hz.of_dvd ha'))
    simp only [pt,e,sub_self] at det
    have hd : (p:ℤ) ∣ ((y:ℤ)-x)*(z-x)*(z-y) := by
      convert Int.modEq_zero_iff_dvd.mp det.symm using 1
      ring
    have prime := Nat.prime_iff_prime_int.mp hp
    rw [prime.dvd_mul, prime.dvd_mul, ← Int.modEq_iff_dvd, ← Int.modEq_iff_dvd,
        ← Int.modEq_iff_dvd, Int.natCast_modEq_iff, Int.natCast_modEq_iff,
        Int.natCast_modEq_iff] at hd
    exact hd.elim (fun h => h.elim dxy dxz) dyz



/-- Two digits agree and the third differs. -/
theorem two_low (hp : Nat.Prime p) (ha : 1 ≤ a)
    (hx : x < p^(a+1)) (hy : y < p^(a+1)) (ne : x ≠ y)
    (dxy : x%p = y%p) (dxz : x%p ≠ z%p) :
    ¬Flat ((p:ℤ)^(a+1)) ((p:ℤ)^cost p (a+1))
      (pt p (a+1) x) (pt p (a+1) y) (pt p (a+1) z) := by
  apply exclude (s:=1) (T:=stride p-1) hp (by omega)
  · unfold stride cost
    split <;> omega
  · exact mod_nat.mpr (by rw [pow_one]; exact dxy)
  · exact fun h => ne ((mod_nat.mp h).eq_of_lt_of_lt hx hy)
  · exact separates hp (Ne.symm dxz)
  · intro i hi hia d
    constructor
    · unfold stride cost
      split <;> omega
    · exact dvd_trans (pow_dvd_pow _ (show i + (stride p - 1) ≤ stride p * i by
        unfold stride; split <;> omega)) (shared (a:=a+1) d)

theorem graph (hp : Nat.Prime p) (ha : 0 < a) (hx : x < p^a) (hy : y < p^a)
    (hz : z < p^a) (nxy : x ≠ y) (nxz : x ≠ z) (nyz : y ≠ z) :
    ¬Flat ((p:ℤ)^a) ((p:ℤ)^cost p a) (pt p a x) (pt p a y) (pt p a z) := by
  induction a generalizing x y z with
  | zero => omega
  | succ a ih =>
    by_cases h : a = 0
    · subst a
      simp only [Nat.zero_add,pow_one] at hx hy hz
      have odd : p ≠ 2 := by omega
      exact distinct_low hp le_rfl (by simp [cost,odd])
        (by rwa [Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy])
        (by rwa [Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hz])
        (by rwa [Nat.mod_eq_of_lt hy,Nat.mod_eq_of_lt hz])
    intro flat
    by_cases dxy : x%p = y%p
    · by_cases dxz : x%p = z%p
      · have lt (u : ℕ) (hu : u < p^(a+1)) : u/p < p^a :=
          (Nat.div_lt_iff_lt_mul hp.pos).mpr (by rwa [← pow_succ])
        have ne {u v : ℕ} (hm : u%p = v%p) (hn : u ≠ v) : u/p ≠ v/p := by
          intro e
          apply hn
          calc
            u = u%p + p*(u/p) := (Nat.mod_add_div u p).symm
            _ = v%p + p*(v/p) := by rw [e,hm]
            _ = v := Nat.mod_add_div v p
        apply ih (by omega) (lt _ hx) (lt _ hy) (lt _ hz) (ne dxy nxy) (ne dxz nxz)
          (ne (dxy.symm.trans dxz) nyz)
        have eq : cost p (a+1) = stride p + cost p a := by
          unfold cost stride
          split <;> omega
        rw [pow_succ',eq,pow_add] at flat
        have hn : (p:ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
        exact shrink hn (pow_ne_zero _ hn) flat (diff_digit dxy.symm) (diff_encode dxy.symm)
          (diff_digit dxz.symm) (diff_encode dxz.symm)
      · exact two_low hp (by omega) hx hy nxy dxy dxz flat
    by_cases dxz : x%p = z%p
    · exact two_low hp (by omega) hx hz nxz dxz dxy flat.swap
    by_cases dyz : y%p = z%p
    · exact two_low hp (by omega) hy hz nyz dyz (Ne.symm dxy) flat.rotate
    exact distinct_low hp (by omega) (by unfold cost; split <;> omega) dxy dxz dyz flat



def tagged (p a D label x : ℕ) : Point :=
  (x, (label:ℤ) + (p:ℤ)^D * encode p a x)

variable {D i j : ℕ}

theorem mixed (hp : Nat.Prime p) (ha : 0 < a) (hx : x < p^a) (hy : y < p^a)
    (hi : i < p^D) (hj : j < p^D) (nxy : x ≠ y) (nij : i ≠ j) :
    ¬Flat ((p:ℤ)^a) ((p:ℤ)^(D + cost p a))
      (tagged p a D i x) (tagged p a D i y) (tagged p a D j z) := by
  apply exclude (s:=0) (T:=D) hp (by omega) (by omega)
  · simp
  · exact fun h => nxy ((mod_nat.mp h).eq_of_lt_of_lt hx hy)
  · simp only [tagged]
    intro h
    have e := (Int.modEq_iff_dvd.mpr h)
    have h' : (i:ℤ) ≡ j [ZMOD (p:ℤ)^D] := low.symm.trans (e.trans low)
    rw [← Int.natCast_pow,Int.natCast_modEq_iff] at h'
    exact nij (h'.eq_of_lt_of_lt hi hj)
  · intro l _ hl d
    constructor
    · unfold cost; split <;> omega
    · simp only [tagged,add_sub_add_left_eq_sub, ← mul_sub]
      rw [Nat.add_comm, pow_add]
      exact mul_dvd_mul_left _ (dvd_trans
        (pow_dvd_pow _ (show l ≤ stride p * l by unfold stride; split <;> omega))
        (shared (a:=a) d))

theorem same (hp : Nat.Prime p) (ha : 0 < a) (hx : x < p^a) (hy : y < p^a)
    (hz : z < p^a) (nxy : x ≠ y) (nxz : x ≠ z) (nyz : y ≠ z) :
    ¬Flat ((p:ℤ)^a) ((p:ℤ)^(D + cost p a))
      (tagged p a D i x) (tagged p a D i y) (tagged p a D i z) := by
  intro h
  apply graph hp ha hx hy hz nxy nxz nyz
  rw [pow_add, ← one_mul ((p:ℤ)^a)] at h
  apply shrink one_ne_zero (pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.ne_zero)) h <;>
    simp [tagged,pt,mul_sub]

theorem flatten {A B C : Point} (hb : D + cost p a ≤ b)
    (h : Line (p^a) (p^b) A B C) : Flat ((p:ℤ)^a) ((p:ℤ)^(D+cost p a)) A B C := by
  obtain ⟨i,j,u,v,hx,hy,hz,hw⟩ := h
  simp only [Int.natCast_pow] at hx hy hz hw
  exact ⟨i*u,i*v,j*u,j*v,hx.symm,hy.symm.of_dvd (pow_dvd_pow _ hb),
    hz.symm,hw.symm.of_dvd (pow_dvd_pow _ hb),by ring⟩

/-- Among the tagged points, a collinear triple requires three different labels. -/
theorem localCap (p a b D t : ℕ) (hp : Nat.Prime p) (ha : 0 < a) (ht : t ≤ p^D)
    (hb : D + cost p a ≤ b) :
    ∃ f : Fin t × Fin (p^a) → Point, ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      Line (p^a) (p^b) (f i) (f j) (f k) →
      i.1 ≠ j.1 ∧ i.1 ≠ k.1 ∧ j.1 ≠ k.1 := by
  let f (i : Fin t × Fin (p^a)) := tagged p a D i.1.val i.2.val
  refine ⟨f, ?_⟩
  have pair (i j k : Fin t × Fin (p^a)) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
      (h : Flat ((p:ℤ)^a) ((p:ℤ)^(D+cost p a)) (f i) (f j) (f k)) : i.1 ≠ j.1 := by
    obtain ⟨i,x⟩ := i
    obtain ⟨j,y⟩ := j
    obtain ⟨k,z⟩ := k
    change i ≠ j
    intro e
    subst j
    have xy : x.val ≠ y.val := fun he => ij (Prod.ext rfl (Fin.ext he))
    by_cases q : i = k
    · subst k
      exact same hp ha x.isLt y.isLt z.isLt xy (fun e => ik (Prod.ext rfl (Fin.ext e)))
        (fun e => jk (Prod.ext rfl (Fin.ext e))) h
    · exact mixed hp ha x.isLt y.isLt (i.isLt.trans_le ht) (k.isLt.trans_le ht)
        xy (fun e => q (Fin.ext e)) h
  intro i j k ij ik jk line
  have h := flatten hb line
  exact ⟨pair i j k ij ik jk h, pair i k j ik ij jk.symm h.swap,
    pair j k i jk ij.symm ik.symm h.rotate⟩

end Torus.Digits
