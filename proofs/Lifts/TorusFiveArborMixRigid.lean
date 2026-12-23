import TorusFiveArborMixAdvance
namespace Torus.Mirror.Spin.Mixing
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z v w α β : ZMod p} {D:Curve p}

variable {f g:ZMod p→ZMod p} {q j:ℕ} {U R:ZMod p→Point}

open Torus.TwoRows
variable {c s l:ℕ}

omit [Fact p.Prime] in
theorem start_cluster (q:ℕ) (U:F→Point) (P:Enough p m l) (X:p≤S.card+l):
    Cluster q 0 U S:=by
  obtain ⟨_,_,_,_,B⟩:=P
  exact ⟨S,Subset.rfl,by omega,by simp [Int.modEq_one]⟩

theorem rigid (H:Arc (Parabola.graph f)) (K:Arc (Parabola.graph g))
    (P:Enough p (c*(m*s)) l) (Q:q.Prime) (M:0<m*s) (G:q∣m*s)
    (I:Narrow m c U S) (J:Narrow m c R T)
    (A:p≤S.card+l) (B:p≤T.card+l)
    (L:Safe m (q^b*s) f g U R S T) (E:Safe m (q^b*s) g f R U T S):f=g:=by
  by_contra N
  have C (j:ℕ):Cluster q j U S ∧ Cluster q j R T:=by
    induction j with
    | zero=>exact ⟨start_cluster _ _ P A,start_cluster _ _ P B⟩
    | succ j ih=>exact ⟨advance K H (Ne.symm N) P Q M G J A E ih.2,advance H K N P Q M G I B L ih.1⟩
  exact terminal H K N P Q M I B L (C b).1

theorem universal (H:Arc (Parabola.graph f)) (K:Arc (Parabola.graph g))
    (P:Enough p (m*(m*s)) l) (Q:q.Prime) (M:0<m*s) (G:q∣m*s)
    (A:p≤S.card+l) (B:p≤T.card+l)
    (L:Safe m (q^b*s) f g U R S T) (E:Safe m (q^b*s) g f R U T S):f=g:=by
  let :NeZero m:=⟨by intro h;rw [h,zero_mul] at M;omega⟩
  apply rigid H K P Q M G _ _ A B L E
  all_goals exact ⟨univ,(ZMod.card m).le,fun _ _=>mem_univ _⟩

#print axioms rigid
#print axioms universal

end
end Torus.Mirror.Spin.Mixing
