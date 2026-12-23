import TorusFiveCrossBlock
namespace Torus.Transversal
open Finset Strips Stack Chord Mirror.Spin
open scoped Classical
noncomputable section
variable {a b c d k r n p q:ℕ} [Fact p.Prime] [Fact q.Prime] {I:Type} [Fintype I] {f:I→Point} {i j u:I}


theorem row_inj (hc:c.Prime) (ha:0<a) (s:Rigid a b p)
    (h:Uniform (a*c*p) (b*c^k*p^2) f) (cp:(a*c*(b*c^k)).Coprime (p*p^2))
    (co:(a*b).Coprime (c*c^k)) (sz:Mirror.Spin.threshold (2*c)≤p)
    (l:low p (f i)=low p (f u)) (ne:col (a*c) (f i)≠col (a*c) (f u))
    (x:col (a*c) (f j)=col (a*c) (f i)) (y:low p (f j)=low p (f i))
    (z:low (c^k) (f j)=low (c^k) (f i)) : col p (f j)=col p (f i) := by
  have v:=(cp.of_dvd_left (show c*c^k∣a*c*(b*c^k) by
    rw [mul_mul_mul_comm];exact dvd_mul_left _ _))
  obtain ⟨A,U⟩:=flow_exists h co v ha hc.pos s i
  obtain ⟨B,V⟩:=flow_exists h co v ha hc.pos s u
  have L:=clear_of U V h cp co l ne
  have E:=coincide hc sz (U.arc h cp) (V.arc h cp) L
    (clear_of V U h cp co l.symm ne.symm)
  have f1 (j:I) (x:col (a*c) (f j)=col (a*c) (f i)) (y:low p (f j)=low p (f i)) :
      A (col p (f j))=j :=
    (h.local_stable co v ha hc.pos (Tree.prime p).pos s _ _
      ((ZMod.intCast_eq_intCast_iff _ _ _).mp ((U.col_eq _).trans x.symm))
      ((U.mark _).trans y.symm)).2 (U.at_r _)
  by_contra g
  have w:=L.free _ _ (col p (f i)) (Ne.symm g) (by rw [E];simp [det])
  have t:=(ZMod.intCast_eq_intCast_iff _ _ _).mp z
  have e:(f (A (col p (f j)))).2 ≡ (f (A (col p (f i)))).2 [ZMOD (c^k:ℕ)] := by
    rwa [f1 i rfl rfl,f1 j x y]
  exact (lt_irrefl k) (slope_step hc (L.fixed _ _) w e).1

#print axioms row_inj

end
end Torus.Transversal
