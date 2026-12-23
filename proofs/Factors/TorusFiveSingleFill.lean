import TorusFiveSyncPeriod
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {a b d n t s x y k:ℕ} {z:ℕ→ℤ} {f:ℕ→ZMod 2} {i l A B:ZMod 2}
local notation "bit" => (1:ZMod 2)

def Filled (a d:ℕ) (z:ℕ→ℤ) :=
  ∀ x<2^(a+1), ∀ j≤d, load (a+1) j (1:ZMod 2) z x=2^a

theorem Feasible.filled (h:Feasible 2 (a+2) (2*(a+2)-1) z) :
    Filled (a+1) a z := by
  intro x hx d hd
  let L (w:ℕ×ZMod 2) := load (a+2) w.1 w.2 z x
  have g : ∀ w∈Allowed 2 (a+1), L w≤2^(a+1) := by
    rintro ⟨j,l⟩ hj
    rcases (allowed_iff.mp hj).2 with nl|e
    · exact load_any h.free hx nl
    exact top_limit h.free (by omega) hx l
  have w : (d,bit)∈Allowed 2 (a+1) :=
    allowed_iff.mpr ⟨Nat.lt_succ_of_le hd,.inl one_ne_zero⟩
  apply le_antisymm (g _ w)
  by_contra! e
  have b := sum_lt_sum g ⟨_,w,e⟩
  rw [sum_const,smul_eq_mul,allowed_size (by omega),show 2-1=1 by decide,mul_one] at b
  have v := atom_total h.lip (a+1) a x
  rw [show 2-1=1 by decide,mul_one] at v
  exact b.not_ge v

theorem Filled.lower (h:Filled a d z) (le:s≤d) : Filled a s z :=
  fun x hx j hj => h x hx j (hj.trans le)

theorem before_zero (b:Prefix 2 (a+1) (t+1) z) (hx:x<2^a) (hj:d≤t)
    (i:ZMod 2) : cross a d bit z i x=0 := by
  apply sum_eq_zero
  intro l _
  apply sum_eq_zero
  intro y hy
  apply ite_eq_right
  rintro ⟨li,w⟩
  have u := (pow_dvd_pow (2:ℤ) (show 0+1+d≤t+1 by omega)).trans
    (b _ (put_lt i hx) _ (put_lt l (mem_range.mp hy)))
  have e := w.dvd_iff.mp u
  rw [show 0+1+d=d+1 by omega,Nat.cast_ofNat,pow_succ,ZMod.val_one,Int.natCast_one,mul_one,mul_dvd_mul_iff_left
    (pow_ne_zero d (by decide:(2:ℤ)≠0)),←Int.modEq_iff_dvd] at e
  have q : (put i x:ZMod 2)=put l y := by
    rw [←Int.cast_natCast (put i x),←Int.cast_natCast (put l y),ZMod.intCast_eq_intCast_iff]
    exact e
  rw [put_cast,put_cast] at q
  exact li q.symm

theorem Filled.child (h:Filled (a+1) (t+1) z) (b:Prefix 2 (a+2) (t+1) z)
    (lip:Lip 2 z) (i:ZMod 2) : Filled a t (Torus.Tree.child z i) := by
  intro x hx j hj
  have g := h _ (put_lt i hx) j (by omega)
  rw [load_step lip,before_zero b hx hj,pow_succ'] at g
  omega

#print axioms Feasible.filled
#print axioms Filled.child
end Torus.Pencil
