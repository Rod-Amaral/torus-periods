import TorusFiveFlipPeriod
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {a b d n t s x y k j m r:ℕ} {z u:ℕ→ℤ} {f:ℕ→ZMod 2} {i l A B:ZMod 2}
local notation "bit" => (1:ZMod 2)

theorem valence (lip:Lip 2 z) (a x:ℕ) (hx:x<2^(a+1)) :
    2^a ∣ load (a+1) 0 bit z x := by
  induction a generalizing z x with
  | zero => simp
  | succ a ih =>
    obtain ⟨i,y,hy,rfl⟩ := breakdown hx
    have e (b:ℕ) (z:ℕ→ℤ) (x:ℕ) : useU 2 b z x=load b 0 bit z x := by
      rw [useU,show units 2={bit} by decide,sum_singleton]
    have w := use_step lip (a+1) y i
    rw [e,e] at w
    rw [w]
    apply dvd_add (dvd_mul_left _ _)
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih (lip.sub i) _ hy)

theorem load_zero_width (d x:ℕ) (z:ℕ→ℤ) : load 0 d bit z x=0 := by
  simp [load,wt]

theorem Feasible.subtree (h:Feasible 2 (a+1) n z) (i:ZMod 2) :
    Feasible 2 a n (child z i) :=
  (h.raise_height (Nat.le_succ n)).restrict i

theorem Feasible.with_gap (h:Feasible 2 a n z) (q:Quiet 2 a z) :
    Feasible 2 a n (Torus.Tree.cut 2 a z) :=
  (h.raise_height (Nat.le_succ n)).cut q

theorem Feasible.double_valence (h:Feasible 2 a n z) (q:Quiet 2 a z)
    (miss:∀ y<2^a, load a 1 bit z y=0) (hx:x<2^a) :
    2^a ∣ 2*load a 2 bit z x := by
  cases a with
  | zero => simp
  | succ a =>
    let w:=Torus.Tree.cut 2 (a+1) z
    have quiet : Quiet 2 (a+1) w := by
      intro y hy r hr
      have ne := mem_units.mp hr
      rw [show r=bit from (by decide : ∀ i:ZMod 2,i≠0 → i=1) r ne]
      rw [←shift_load h.lip q 0 bit hy]
      exact miss _ hy
    rw [shift_load h.lip q 1 bit hx,shift_load (h.with_gap q).lip quiet 0 bit hx,pow_succ']
    exact mul_dvd_mul_left _ (valence ((h.with_gap q).with_gap quiet).lip a x hx)

theorem match_two (li:l≠i) (d x y:ℕ) (w:ℤ) :
    matchAt 2 d 0 bit ((put l y:ℤ)-put i x) w ↔
      (2:ℤ)^d∣w ∧ ¬(2:ℤ)^(d+1)∣w := by
  let X:ℤ:=(put l y:ℤ)-put i x
  have odd : ¬(2:ℤ)∣X := odd_diff (Ne.symm li) x y
  simp only [matchAt,Nat.cast_ofNat,ZMod.val_one,Int.natCast_one,mul_one,show 0+1+d=d+1 by omega]
  constructor
  · intro e
    refine ⟨(e.of_dvd (pow_dvd_pow _ (Nat.le_succ d))).dvd_iff.mpr (dvd_mul_right _ _),?_⟩
    intro g
    have k:=e.dvd_iff.mp g
    rw [pow_succ,mul_dvd_mul_iff_left (pow_ne_zero _ (by decide:(2:ℤ)≠0))] at k
    exact odd k
  rintro ⟨⟨c,rfl⟩,no⟩
  rw [pow_succ,mul_dvd_mul_iff_left (pow_ne_zero _ (by decide:(2:ℤ)≠0))] at no
  rw [pow_succ]
  apply Int.ModEq.mul_left'
  change c ≡ X [ZMOD 2]
  rw [Int.modEq_iff_dvd]
  omega

#print axioms Feasible.double_valence
#print axioms match_two
end Torus.Pencil
