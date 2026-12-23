import TorusFiveCrossPaint
namespace Torus.Transversal
open Finset Strips Stack Chord Mirror.Spin
open scoped Classical
noncomputable section
variable {a b c d k r n p q:ℕ} [Fact p.Prime] [Fact q.Prime] {I:Type} [Fintype I] {f:I→Point} {i j u:I}

local notation "P" => ZMod p
local notation "Q" => ZMod q
local notation "C" => ZMod c

local notation "T" => ZMod 3
local notation "Short" => p+2*(3^(k+2)/p)<4*q
variable {F G H:ZMod p→I} {t:ZMod q}

def weigh (A B D X Y U:ZMod q) : Prop :=
  U*(B-A)=X*(B-D)+Y*(D-A)

omit [Fintype I] [Fact p.Prime] in
theorem weigh_of {z:I} (r:low q (f z)=low q (f u))
    (e:readout t (f j)=readout t (f i)) (d:readout t (f z)=readout t (f i)) :
    weigh (low q (f i)) (low q (f j)) (low q (f u)) (col q (f i)) (col q (f j)) (col q (f z)) := by
  unfold readout at e d
  rw [r] at d
  unfold weigh
  linear_combination (low q (f j)-low q (f i))*d - (low q (f u)-low q (f i))*e

omit [Fact p.Prime] in
theorem unweigh {A B D X Y Z U V W:Q} (a:weigh B D A Y Z U)
    (b:weigh D A B Z X V) (c:weigh A B D X Y W) :
    2*X*(B-D)=W*(B-A)+V*(A-D)-U*(D-B) := by
  unfold weigh at *
  linear_combination a-b-c

variable (h:Stage 3 (k+2) q p f)
include h

theorem Stage.compare_side {i' j' u':I} {L:P}
    (x:col 3 (f u)=col 3 (f u')) (a:side q f i j u L) (b:side q f i' j' u' L) :
    low q (f u)=low q (f u') ∧
    ∃U:Q,weigh (low q (f i)) (low q (f j)) (low q (f u)) (col q (f i)) (col q (f j)) U ∧
      weigh (low q (f i')) (low q (f j')) (low q (f u')) (col q (f i')) (col q (f j')) U := by
  obtain ⟨z,e,v,d,t,tj,tz⟩:=a
  obtain ⟨w,r,s,g,t2,Tj,Tw⟩:=b
  obtain ⟨M,N⟩:=h.read (r.trans (x.symm.trans e.symm)) (d.trans g.symm)
  exact ⟨v.symm.trans (N.trans s),_,weigh_of v tj tz,by rw [M];exact weigh_of s Tj Tw⟩

theorem Stage.invert (short:Short) {m n:P} {L:P × P × P}
    (a:painted q f m L) (b:painted q f n L) : m=n := by
  obtain ⟨i,j,u,X,Y,Z,x,_,_,l,r,s⟩:=a
  obtain ⟨i',j',u',X',Y',Z',x',_,_,l',r',s'⟩:=b
  obtain ⟨A,U,un,un'⟩:=h.compare_side (X.trans X'.symm) l l'
  obtain ⟨B,V,vn,vn'⟩:=h.compare_side (Y.trans Y'.symm) r r'
  obtain ⟨D,W,wn,wn'⟩:=h.compare_side (Z.trans Z'.symm) s s'
  have e:=unweigh un vn wn
  have g:=unweigh un' vn' wn'
  rw [←A,←B,←D] at g
  have nz:((2:ℕ):Q)≠0:=by
    intro w
    have := Nat.le_of_dvd (by decide:0<2) ((ZMod.natCast_eq_zero_iff 2 q).mp w)
    have:=h.large
    omega
  have g2:(2:Q)≠0:=by simpa using nz
  have d:low q (f j)≠low q (f u):=by
    intro k
    have E:=h.disjoint (by decide) short k
    rw [Y,Z] at E
    exact (by decide:(1:ZMod 3)≠2) E
  have R:=mul_left_cancel₀ g2 (mul_right_cancel₀ (sub_ne_zero.mpr d) (e.trans g.symm))
  exact x.symm.trans ((h.fixed (X.trans X'.symm) R A).trans x')

#print axioms Stage.invert

end
end Torus.Transversal
