import TorusFiveMassArc

/-! Splitting the entries of each block on an inclined line
    by the next output digit after subtracting the lifted equation. -/
namespace Torus.Five.Profile.Sheet
open Torus.Pencil Torus.Tree Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} (P : Sheet T) {x y i j k c h s : K} {u v : I}

variable {t r d w : K}

def carry (s t : K) (u : I) := (P.Z u-rep s*(u.val:ℤ)-rep t)/5

def part (s t x r : K) := (P.bag x (s*x+t)).filter (fun u => (P.carry s t u:K)=r)
def wt (s t x r : K) := (P.part s t x r).card

theorem wt_sum (s t x : K) : ∑ r, P.wt s t x r=(P.block x).total (s*x+t) := by
  rw [← P.bag_total]
  exact (card_eq_sum_card_fiberwise
    (show Set.MapsTo (fun u => (P.carry s t u:K)) ↑(P.bag x (s*x+t)) (univ : Finset K)
      from fun _ _ => mem_univ _)).symm

def plane : Layer T where
  pts := univ
  d := 2
  le := by decide
  a := P.a
  Z := P.Z
  value := fun x _ => P.code x

def cut (s t d w : K) :=
  P.plane.view (j:=0) (w:=2) (by decide) (Core.limit s d) 0 (rep t+5*rep w)

theorem regular (sn : s ≠ 0) (t d w : K) : (P.cut s t d w).regular := by
  refine Or.inl ⟨show 0<2 by decide,?_⟩
  change ¬ (5:ℕ) ∣ s.val + 5*d.val
  rw [← ZMod.natCast_eq_zero_iff]
  simpa [show (5:K) = 0 by decide] using sn

theorem carry_eq (m : u ∈ P.bag x (s*x+t)) :
    P.Z u-rep s*(u.val:ℤ)-rep t=5*P.carry s t u := by
  obtain ⟨p,q⟩ := P.inside_bag.mp m
  have E : (P.Z u:K)=s*(u.val:K)+t := by rw [p];exact q
  exact (Int.mul_ediv_cancel' (five_dvd _ (by simp [E]))).symm

theorem included (e : r=d*x+w) : P.part s t x r ⊆ (P.cut s t d w).col x := by
  intro u hu
  obtain ⟨m,h⟩ := mem_filter.mp hu
  have ex := (P.inside_bag.mp m).1
  obtain ⟨b,hb⟩ := five_dvd (P.carry s t u-rep d*(u.val:ℤ)-rep w) (by simp [ex,h,e])
  apply P.plane.select (j:=0) (w:=2) (by decide) (Core.limit s d) 0
    (rep t+5*rep w) (mem_univ _) (q:=u.val)
  · ring
  · have eq := P.carry_eq m
    refine ⟨b,?_⟩
    change P.Z u-((↑(s.val+5*d.val):ℤ))*u.val-(rep t+5*rep w) = _
    simp only [rep,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hb eq ⊢
    linear_combination eq+5*hb
  rw [Int.cast_natCast,ex]

#print axioms included
end Torus.Five.Profile.Sheet
