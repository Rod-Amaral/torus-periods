import TorusFivePairedRays

namespace Torus.Paired
open Finset Tall Shear
open scoped Classical
variable {a p : ℕ} [Fact p.Prime] (B : Board a p)

def reduce (p : ℕ) (u : Point) : Point := (u.1,u.2/p)

theorem restore {A U V : Point} (u : (U.2:ZMod p) = A.2) (v : (V.2:ZMod p) = A.2)
    (L : Line p p (reduce p A) (reduce p U) (reduce p V)) : Line p (p^2) A U V := by
  obtain ⟨l,m,r,s,lx,ly,mx,my⟩ := L
  have move {C : Point} (hc : (C.2:ZMod p)=A.2) {k : ℤ}
      (e : (reduce p C).2-(reduce p A).2 ≡ k*s [ZMOD p]) :
      C.2-A.2 ≡ k*((p:ℤ)*s) [ZMOD (p^2:ℕ)] := by
    have low : C.2%p=A.2%p := (ZMod.intCast_eq_intCast_iff ..).mp hc
    have eq : C.2-A.2=(p:ℤ)*(C.2/p-A.2/p) := by
      linear_combination low - Int.emod_add_mul_ediv C.2 p + Int.emod_add_mul_ediv A.2 p
    rw [eq,mul_left_comm,pow_two,Nat.cast_mul]
    exact e.mul_left'
  exact ⟨l,m,r,(p:ℤ)*s,lx,move u ly,mx,move v my⟩

omit [Fact p.Prime] in
theorem Board.line {P D : Point} {i j l} (hi : i∈B.on P D) (hj : j∈B.on P D) (hl : l∈B.on P D) :
    Line (W a) (H a) (B.f i) (B.f j) (B.f l) := by
  obtain ⟨u,x,y⟩ := (on_iff (mem_filter.mp hi).2).mp (mem_filter.mp hj).2
  obtain ⟨v,r,s⟩ := (on_iff (mem_filter.mp hi).2).mp (mem_filter.mp hl).2
  exact ⟨u,v,D.1,D.2,x,y,r,s⟩

theorem Board.thin (odd : 2<p) {P D : Point} (no : ¬mixed (B.on P D) B.Y) :
    (B.on P D).card ≤ p+1 := by
  have eq {i j} (hi : i∈B.on P D) (hj : j∈B.on P D) : B.Y i=B.Y j :=
    by_contra fun e => no ⟨i,hi,j,hj,e⟩
  let e := (equivFin (B.on P D)).symm
  have inj : Function.Injective (fun i => (e i).val) := fun _ _ he => e.injective (Subtype.ext he)
  have cap : HasCap p p (B.on P D).card := by
    refine ⟨fun i => reduce p (B.f (e i)),?_⟩
    intro i j k ij ik jk L
    exact B.avoid odd (inj.ne ij) (inj.ne ik) (inj.ne jk)
      (B.line (e i).property (e j).property (e k).property)
      (restore (eq (e j).property (e i).property) (eq (e k).property (e i).property) L)
  have h := le_tau (Tree.prime p).pos cap
  rwa [plane p (Tree.prime p) odd] at h

theorem Board.gap (odd : 2<p) (P : Point) {D : Point} (d : short a D) :
    (B.on P D).card ≤ p+1 ∨ (B.on P D).card = 2*p := by
  by_cases m : mixed (B.on P D) B.Y
  · exact Or.inr (B.twice odd P d m).1
  exact Or.inl (B.thin odd m)

#print axioms Board.gap
end Torus.Paired
