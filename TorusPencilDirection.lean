import TorusPencilCriterion

/-! On a compatible graph at the critical height, two simultaneous
congruences through an anchor are exactly a collinear triple. -/
namespace Torus.Pencil
open Finset Torus.Tree
variable {p a d t x i j : ℕ} [Fact p.Prime] {z : ℕ → ℤ}

def Direction (p a d t : ℕ) := d ≤ a ∧ t < p^a ∧ (¬ p ∣ t ∨ d=a)

theorem together (dir : Direction p a d t)
    (fi : fits p a d t ((i:ℤ)-x) (z i-z x))
    (fj : fits p a d t ((j:ℤ)-x) (z j-z x)) :
    Line (p^a) (p^(2*a+1)) (pt p z x) (pt p z i) (pt p z j) := by
  have ht : (t:ZMod p) ≠ 0 ∨ d=a := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact dir.2.2
  rcases ht with unit|last
  · obtain ⟨u,hu⟩ := Torus.Tree.inv unit a
    have line {w : ℕ} (fw : fits p a d t ((w:ℤ)-x) (z w-z x)) :
        ∃ b : ℤ, (w:ℤ)-x ≡ b*u [ZMOD (p^a : ℕ)] ∧
          (p:ℤ)*z w-p*z x = b*(p:ℤ)^(d+1) := by
      obtain ⟨b,hb,eq⟩ := solve fw
      refine ⟨b,?_,?_⟩
      · rw [Nat.cast_pow]
        apply Int.ModEq.trans _ (eq.mul_right u).symm
        rw [mul_right_comm]
        simpa using hu.symm.mul_right ((w:ℤ)-x)
      · rw [← mul_sub,hb,pow_succ]; ring
    obtain ⟨b,bx,by'⟩ := line fi
    obtain ⟨c,cx,cy⟩ := line fj
    exact ⟨b,c,u,(p:ℤ)^(d+1),bx,by dsimp [pt]; rw [by'],cx,by dsimp [pt]; rw [cy]⟩
  · have line {w : ℕ} (fw : fits p a d t ((w:ℤ)-x) (z w-z x)) :
        (p:ℤ)*z w-p*z x ≡ ((w:ℤ)-x)*((p:ℤ)^(d+1)*t) [ZMOD (p^(2*a+1) : ℕ)] := by
      rw [Nat.cast_pow,show 2*a+1=a+d+1 by omega,pow_succ' _ (a+d),← mul_sub,
        show ((w:ℤ)-x)*((p:ℤ)^(d+1)*t) = p*(p^d*t*((w:ℤ)-x)) by ring]
      exact Int.ModEq.mul_left' fw
    exact ⟨(i:ℤ)-x,(j:ℤ)-x,1,(p:ℤ)^(d+1)*t,by simp [pt],line fi,by simp [pt],line fj⟩

theorem inverse {t : ℤ} (nd : ¬(p:ℤ) ∣ t) (a : ℕ) :
    ∃ u : ℤ, t*u ≡ 1 [ZMOD (p:ℤ)^a] := by
  by_cases ha : a = 0
  · subst a; exact ⟨0,by simp [Int.ModEq]⟩
  have gcd := Shear.gcd_at (prime p) (a:=a) (x:=t) (j:=0) (by omega)
    (by simp) (by simpa using nd)
  rw [Nat.cast_pow,pow_zero] at gcd
  refine ⟨t.gcdA ((p:ℤ)^a),?_⟩
  rw [Int.modEq_iff_dvd]
  have e := Int.gcd_eq_gcd_ab t ((p:ℤ)^a)
  rw [gcd,Nat.cast_one] at e
  rw [e,add_sub_cancel_left]
  exact dvd_mul_right _ _

private theorem pick (p a : ℕ) (w : ℤ) :
    ∃ d < a+1, ∃ t : ℤ, w = (p:ℤ)^d*t ∧ (¬ (p:ℤ) ∣ t ∨ d+1 = a+1) := by
  induction a generalizing w with
  | zero => exact ⟨0,by decide,w,by simp,Or.inr rfl⟩
  | succ a ih =>
    by_cases h : (p:ℤ) ∣ w
    · obtain ⟨v,rfl⟩ := h
      obtain ⟨d,lt,t,eq,rest⟩ := ih v
      exact ⟨d+1,by omega,t,by rw [eq,pow_succ',mul_assoc],rest.imp_right (fun e => by omega)⟩
    exact ⟨0,by omega,w,by simp,Or.inl h⟩


theorem scale (ha : 0 < a) {u v : ℤ} (nu : ¬ (p:ℤ) ∣ u) :
    ∃ d t, Direction p a d t ∧
      ∀ X Y : ℤ, u*Y = p*v*X → Y ≡ (p:ℤ)*(p^d*t*X) [ZMOD (p:ℤ)^(a+d+1)] := by
  obtain ⟨d,hd,w,hw,limit⟩ := pick p a v
  obtain ⟨b,hb⟩ := inverse nu (a+d+1)
  let t := (↑(w*b) : ZMod (p^a)).val
  have ht : w*b ≡ (t:ℤ) [ZMOD (p:ℤ)^a] := by
    rw [← Nat.cast_pow,← ZMod.intCast_eq_intCast_iff,Int.cast_natCast]
    exact (ZMod.natCast_zmod_val _).symm
  have ok : ¬ p ∣ t ∨ d=a := by
    rcases limit with nw|last
    · left
      intro div
      have e : (p:ℤ) ∣ w*b :=
        (ht.of_dvd (dvd_pow_self _ ha.ne')).dvd_iff.mpr (Int.ofNat_dvd.mpr div)
      have dub := ((Nat.prime_iff_prime_int.mp (prime p)).dvd_or_dvd e).resolve_left nw
      have dv := (hb.of_dvd (dvd_pow_self _ (by omega))).dvd_iff.mp
        (dvd_mul_of_dvd_right dub u)
      have dd : p ∣ 1 := Int.ofNat_dvd.mp (by simpa using dv)
      exact (prime p).one_lt.not_ge (Nat.le_of_dvd Nat.one_pos dd)
    exact Or.inr (by omega)
  refine ⟨d,t,⟨by omega,ZMod.val_lt _,ok⟩,?_⟩
  intro X Y e
  have hh := (hb.symm.mul_right Y)
  rw [one_mul,mul_right_comm u b,e,hw] at hh
  apply hh.trans
  rw [show (p:ℤ)*(p^d*w)*X*b = p*(p^d*((w*b)*X)) by ring,
    show (p:ℤ)*(p^d*t*X) = p*(p^d*((t:ℤ)*X)) by ring,
    pow_succ' _ (a+d),add_comm a d,pow_add]
  exact ((ht.mul_right X).mul_left').mul_left'

theorem direction_of_line (ha : 0 < a) (hz : Lip p z) (hx : x < p^a)
    (hi : i < p^a) (xi : x ≠ i)
    (line : Line (p^a) (p^(2*a+1)) (pt p z x) (pt p z i) (pt p z j)) :
    ∃ d t, Direction p a d t ∧ fits p a d t ((i:ℤ)-x) (z i-z x) ∧
                             fits p a d t ((j:ℤ)-x) (z j-z x) := by
  obtain ⟨m,n,r,s,rx,ry,sx,sy⟩ := line
  simp only [pt,Nat.cast_pow,← mul_sub] at rx ry sx sy
  obtain ⟨k,hk,u,hu,limit⟩ := pick p a (m*r)
  have short : k < a := by
    by_contra! h
    have div : (p:ℤ)^a ∣ (i:ℤ)-x := rx.dvd_iff.mpr
      (hu.symm ▸ dvd_mul_of_dvd_left (pow_dvd_pow _ h) u)
    exact xi ((Digits.mod_nat.mp div).eq_of_lt_of_lt hx hi)
  have nu := limit.resolve_right (by omega)
  have div : (p:ℤ)^k ∣ (i:ℤ)-x :=
    (rx.of_dvd (pow_dvd_pow _ short.le)).dvd_iff.mpr ⟨u,hu⟩
  have dy : (p:ℤ)^(k+1) ∣ m*s := by
    apply (ry.of_dvd (pow_dvd_pow _ (by omega : k+1 ≤ 2*a+1))).dvd_iff.mp
    rw [pow_succ']
    exact mul_dvd_mul_left _ (hz div)
  obtain ⟨v,hv⟩ := dy
  rw [pow_succ, mul_assoc] at hv
  obtain ⟨d,t,hd,prop⟩ := scale (v:=v) ha nu
  have other : u*(n*s) = p*v*(n*r) := by
    apply mul_left_cancel₀ (pow_ne_zero k (Int.natCast_ne_zero.mpr (prime p).ne_zero))
    rw [← mul_assoc,← hu,← mul_assoc ((p:ℤ)^k),← hv]
    ring
  have use {X Y U V : ℤ} (he : u*V = p*v*U) (e : X ≡ U [ZMOD (p:ℤ)^a])
      (f : p*Y ≡ V [ZMOD (p:ℤ)^(2*a+1)]) : fits p a d t X Y := by
    have le : a+d+1 ≤ 2*a+1 := by have := hd.1;omega
    have ee := (f.of_dvd (pow_dvd_pow _ le)).trans (prop U V he)
    rw [pow_succ' _ (a+d)] at ee
    apply (Int.ModEq.mul_left_cancel' (Int.natCast_ne_zero.mpr (prime p).ne_zero) ee).trans
    rw [add_comm a d,pow_add,mul_assoc,mul_assoc]
    exact (e.symm.mul_left (t:ℤ)).mul_left'
  exact ⟨d,t,hd,use (by rw [hu,hv];ring) rx ry,use other sx sy⟩

#print axioms direction_of_line
end Torus.Pencil
