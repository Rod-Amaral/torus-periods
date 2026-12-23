import TorusFiveCrossRows
namespace Torus.Transversal
open Finset Strips Stack Chord Mirror.Spin
open scoped Classical
noncomputable section
variable {a b c d k r n p q:ℕ} [Fact p.Prime] [Fact q.Prime] {I:Type} [Fintype I] {f:I→Point} {i j u:I}

local notation "P" => ZMod p
local notation "Q" => ZMod q
local notation "C" => ZMod c

variable (h:Stage c k q p f)
include h


theorem Stage.disjoint (odd:2<c) (short: p+2*(c^k/p)<4*q)
    (l:low q (f i)=low q (f u)) : col c (f i)=col c (f u) :=
  Classical.byContradiction (fun ne=>short.not_ge (h.crossed_bound odd ne l))

omit [Fact p.Prime] [Fact q.Prime] in
theorem Stage.different (i:I) : ∃x:C,x≠col c (f i) := by
  let _:Fact c.Prime:=⟨h.small⟩
  exact exists_ne _

theorem Stage.change_p (same:col c (f i)=col c (f j))
    (pmark:low p (f i)=low p (f j)) (v:low c (f i)≠low c (f j))
    (t:Q) (x:C) : ∃u:I,col c (f u)=x ∧ low p (f u)=low p (f i) ∧
      readout t (f u)=readout t (f i) := by
  have H:=h.cap
  rw [mul_comm q c,mul_right_comm c q p,mul_comm (q^2) (c^k),
    mul_right_comm (c^k) (q^2) (p^2)] at H
  have co:(c*p*(c^k*p^2)).Coprime (q*q^2):=by
    have d:=(h.right.of_dvd_left (show q*q^2∣q*c*(q^2*c^k) by
      rw [mul_mul_mul_comm]; exact dvd_mul_right _ _))
    rw [mul_mul_mul_comm]
    exact h.left.symm.mul_left d.symm
  have U:=full H co (Nat.mul_pos h.small.pos (Tree.prime p).pos)
    (Tree.prime q).pos t (readout t (f i))
  have g:=h.read same.symm pmark
  have e:readout t (f j)=readout t (f i):=by rw [readout,readout,g.1,g.2]
  let a:panel f t (readout t (f i)):=⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  let b:panel f t (readout t (f i)):=⟨j,mem_filter.mpr ⟨mem_univ _,e⟩⟩
  have hp:2<p:=(lt_of_lt_of_le (by decide:2<43) h.large).trans h.order
  obtain ⟨u,y,z⟩:=across h.small hp U h.minor (i:=a) (j:=b) same pmark v x
  exact ⟨u.val,y,z,(mem_filter.mp u.property).2⟩

theorem Stage.still_p (odd:2<c) (short:p+2*(c^k/p)<4*q)
    (same:col c (f i)=col c (f j)) (pmark:low p (f i)=low p (f j)) :
    low c (f i)=low c (f j) := by
  by_contra v
  obtain ⟨x,ne⟩:=h.different i
  obtain ⟨u,ux,uy,u0⟩:=h.change_p same pmark v 0 x
  obtain ⟨w,wx,wy,w1⟩:=h.change_p same pmark v 1 x
  obtain ⟨a,b⟩:=h.read (wx.trans ux.symm) (uy.trans wy.symm)
  simp only [readout,zero_mul,sub_zero] at u0
  rw [readout,readout,one_mul,one_mul,←a,←b,u0] at w1
  exact ne (ux.symm.trans (h.disjoint odd short (sub_right_inj.mp w1)))

#print axioms Stage.still_p

end
end Torus.Transversal
