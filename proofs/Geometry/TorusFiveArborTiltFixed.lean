import TorusFiveArborTiltLayer
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

/-- A rule choosing the column from the height, one digit at a time. -/
def Compatible (p a:ℕ) (u:ℤ→ℤ):Prop:=
  ∀d≤a,∀x y, x ≡ y [ZMOD (p:ℤ)^d] → u x ≡ u y [ZMOD (p:ℤ)^d]

def Picks (p a:ℕ) (u:ℤ→ℤ) (w:Point):Prop:=
  w.1 ≡ u w.2 [ZMOD (p:ℤ)^a]

variable {g:ℤ→ι} {u:ℤ→ℤ}

theorem finiteContraction {v:ℤ→ℤ}
    (improve:∀d<a,∀x y,x ≡ y [ZMOD (p:ℤ)^d] → v x ≡ v y [ZMOD (p:ℤ)^(d+1)]):
    (∃x,x ≡ v x [ZMOD (p:ℤ)^a]) ∧
    ∀ x y,x ≡ v x [ZMOD (p:ℤ)^a] → y ≡ v y [ZMOD (p:ℤ)^a] → x ≡ y [ZMOD (p:ℤ)^a]:=by
  constructor
  · suffices H:∀d≤a,∃x,x ≡ v x [ZMOD (p:ℤ)^d] from H a le_rfl
    intro d
    induction d with
    | zero=>intro _;exact ⟨0,by simp [Int.modEq_iff_dvd]⟩
    | succ d ih=>
      intro h
      obtain ⟨x,hx⟩:=ih (by omega)
      exact ⟨v x,improve d h _ _ hx⟩
  intro x y hx hy
  suffices H:∀d≤a,x ≡ y [ZMOD (p:ℤ)^d] from H a le_rfl
  intro d
  induction d with
  | zero=>intro _;simp [Int.modEq_iff_dvd]
  | succ d ih=>
    intro h
    have D:=pow_dvd_pow (p:ℤ) h
    exact (hx.of_dvd D).trans
      ((improve d h x y (ih (by omega))).trans (hy.symm.of_dvd D))

noncomputable def selected (V:Finset ι) (g:ℤ→ι):Finset ι:=
  V.filter fun i=>∃x,g x=i

theorem Layer.unique (G:Layer p a f V g) (U:Compatible p a u):
    ∃! i, i∈selected V g ∧ Picks p a u (f i):=by
  let v (x:ℤ):=u (f (g x)).2
  obtain ⟨⟨x,hx⟩,uniq⟩:=finiteContraction (p:=p) (a:=a) (v:=v)
    (fun d hd x y e=>U _ hd _ _ (G.strict d hd x y e))
  refine ⟨g x,⟨mem_filter.mpr ⟨G.mem _,x,rfl⟩,(G.col _).trans hx⟩,?_⟩
  rintro i ⟨hi,P⟩
  obtain ⟨y,rfl⟩:=(mem_filter.mp hi).2
  exact G.periodic _ _ (uniq _ _ ((G.col y).symm.trans P) hx)

theorem Layer.one (G:Layer p a f V g) (U:Compatible p a u):
    ((selected V g).filter (fun i=>Picks p a u (f i))).card=1:=by
  obtain ⟨i,hi,uniq⟩:=G.unique U
  apply card_eq_one.mpr
  refine ⟨i,?_⟩
  ext j
  rw [mem_filter,mem_singleton]
  exact ⟨fun h=>uniq _ h,fun h=>h.symm ▸ hi⟩

#print axioms finiteContraction
#print axioms Layer.one

end Torus.Projection
