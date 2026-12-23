import TorusFiveArborTiltMatch
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

/-- A choice in each column. Heights agree one digit longer than columns. -/
structure Layer (p a:ℕ) (f:ι→Point) (V:Finset ι) (g:ℤ→ι):Prop where
  mem:∀x,g x∈V
  col:∀x,(f (g x)).1 ≡ x [ZMOD (p:ℤ)^a]
  periodic:∀x y, x ≡ y [ZMOD (p:ℤ)^a] → g x=g y
  strict:∀ j<a,∀x y, x ≡ y [ZMOD (p:ℤ)^j] →
    (f (g x)).2 ≡ (f (g y)).2 [ZMOD (p:ℤ)^(j+1)]

variable {g:ℤ→ι}

theorem Layer.add_digit (hp:p.Prime) (B:Balanced (p^a) k f V) (ha:d<a)
    (G:Layer p d f V g):∃w, Layer p (d+1) f V w:=by
  have move (x:ℤ):∃i∈V, (f i).1 ≡ x [ZMOD (p:ℤ)^(d+1)] ∧
      (f i).2 ≡ (f (g x)).2 [ZMOD (p:ℤ)^(d+1)]:=by
    obtain ⟨i,mi,C,E⟩:=B.next_digit hp (G.mem x) x ha (Int.modEq_iff_dvd.mp (G.col x).symm)
    exact ⟨i,mi,(Int.modEq_iff_dvd.mpr C).symm,(Int.modEq_iff_dvd.mpr E).symm⟩
  choose v M X Y using move
  let u (x:ℤ):=x%((p:ℤ)^(d+1))
  have red (x:ℤ):u x ≡ x [ZMOD (p:ℤ)^(d+1)]:=by
    unfold u Int.ModEq
    rw [Int.emod_emod]
  refine ⟨fun x=>v (u x),fun x=>M _,fun x=>(X _).trans (red x),?_,?_⟩
  · intro x y he
    exact congrArg v (show u x=u y from he)
  intro j hj x y xy
  have low: u x ≡ u y [ZMOD (p:ℤ)^j]:=
    ((red x).of_dvd (pow_dvd_pow _ hj.le)).trans
      (xy.trans ((red y).symm.of_dvd (pow_dvd_pow _ hj.le)))
  have mid: (f (g (u x))).2 ≡ (f (g (u y))).2 [ZMOD (p:ℤ)^(j+1)]:=by
    by_cases h:j=d
    · subst j
      rw [G.periodic _ _ low]
    exact G.strict j (by omega) _ _ low
  have D:=(pow_dvd_pow (p:ℤ) (show j+1≤d+1 by omega))
  exact ((Y _).of_dvd D).trans (mid.trans ((Y _).symm.of_dvd D))

theorem Balanced.layer (hp:p.Prime) (B:Balanced (p^a) k f V) (non:V.Nonempty):
    ∃g,Layer p a f V g:=by
  suffices E:∀ d≤a,∃g,Layer p d f V g from E a le_rfl
  intro d
  induction d with
  | zero=>
    intro _
    obtain ⟨i,hi⟩:=non
    exact ⟨fun _=>i,fun _=>hi,fun _=>by simp [Int.modEq_iff_dvd],
      fun _ _ _=>rfl,fun _ hj=>by omega⟩
  | succ d ih=>
    intro ha
    obtain ⟨g,G⟩:=ih (by omega)
    exact G.add_digit hp B ha

#print axioms Balanced.layer

end Torus.Projection
