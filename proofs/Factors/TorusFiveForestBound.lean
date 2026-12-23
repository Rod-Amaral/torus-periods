import TorusFiveForestProfit
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d s t k x y:ℕ} {f:ℕ→ZMod p} {A i l r:ZMod p}

theorem EvenSplit.short (odd:2<p) (ha:0<a) (E:EvenSplit p a (t+1) f)
    (v:Tint p (a+1+t+1) t z f)
    (h:Feasible p (a+1+t+1) (2*(a+1+t+1)+1) z) : t<p := by
  have g : Distributed p a (t+1) (t+1) z :=
    E.distribute v h (by intro A _ j hj e;omega)
  have link (A:F) : Linked p (a+1+t+1) (t+1) z f A :=
    fun _ hx _ hy ex ey => (v.diff hx hy).mp (ex.trans ey.symm)
  rw [show 2*(a+1+t+1)+1=2*(a+1)+1+(t+1)+t+1 by omega] at h
  obtain ⟨_,_,x,w,low⟩ := E.surplus odd ha g v h link
  have result := low.trans_le (w.2.2.1.limit h (by omega) w.1)
  unfold baseline at result
  rw [Nat.add_mul (a+1) 1,one_mul,add_mul ((a+1)*(p-1)) (p-1)] at result
  have cmp := Nat.lt_of_add_lt_add_left result
  rw [show a+1+t=a+t+1 by omega,pow_succ',mul_left_comm _ p,←mul_assoc] at cmp
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_mul_lt_mul_right cmp)

def EveryFiber (p a t:ℕ) (z:ℕ→ℤ) :=
  ∀ x<p^a, ∃ y<p^a, (p:ℤ)^t ∣ (y:ℤ)-x ∧ ¬(p:ℤ)^(t+1) ∣ z y-z x

theorem EveryFiber.child (g:EveryFiber p (a+1) (t+1) z) (lip:Lip p z) (i:F) :
    EveryFiber p a t (Torus.Tree.child z i) := by
  intro x hx
  obtain ⟨v,hv,d,ne⟩ := g _ (put_lt i hx)
  obtain ⟨l,y,hy,rfl⟩ := breakdown hv
  have r : (put i x:F)=put l y := by
    rw [←Int.cast_natCast (put i x),←Int.cast_natCast (put l y),ZMod.intCast_eq_intCast_iff,
      Int.modEq_iff_dvd]
    exact (dvd_pow_self _ (Nat.succ_ne_zero t)).trans d
  rw [put_cast,put_cast] at r
  subst l
  rw [dx,pow_succ'] at d
  refine ⟨y,hy,Int.dvd_of_mul_dvd_mul_left (Int.natCast_ne_zero.mpr (prime p).ne_zero) d,?_⟩
  rw [dy lip,pow_succ' _ (t+1)] at ne
  exact fun e => ne (mul_dvd_mul_left _ e)

theorem EveryFiber.split (g:EveryFiber p (a+1+t+1) t z)
    (v:Tint p (a+1+t+1) t z f) (lip:Lip p z) :
    EvenSplit p a (t+1) f := by
  induction t generalizing z f with
  | zero =>
    rw [EvenSplit]
    obtain ⟨y,hy,_,e⟩ := g 0 (Nat.pow_pos (prime p).pos)
    refine ⟨⟨0,Nat.pow_pos (prime p).pos,y,hy,fun w => e ((v.diff (Nat.pow_pos (prime p).pos) hy).mp w)⟩,?_⟩
    intro i
    rw [EvenSplit]
    refine ⟨f (put i 0),fun x hx => (v.diff (put_lt i hx) (put_lt i ?_)).mpr ?_⟩
    · exact Nat.pow_pos (prime p).pos
    apply lip
    rw [dx,zero_add,pow_one]
    exact dvd_mul_right _ _
  | succ t ih =>
    rw [EvenSplit]
    obtain ⟨y,hy,_,e⟩ := g 0 (Nat.pow_pos (prime p).pos)
    refine ⟨⟨0,Nat.pow_pos (prime p).pos,y,hy,fun w => e ((v.diff (Nat.pow_pos (prime p).pos) hy).mp w)⟩,?_⟩
    intro i
    exact ih (g.child lip i) (v.down lip i) (Lip.sub lip i)

#print axioms EvenSplit.short
#print axioms EveryFiber.split
end Torus.Pencil
