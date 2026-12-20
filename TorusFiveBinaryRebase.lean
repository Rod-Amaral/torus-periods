import TorusFiveBinaryCompare
import TorusFiveBinaryShift

/-! Two families of normalized pairs, according to whether the tangents agree. -/
namespace Torus.BinaryCases.Geo
variable {p : ℕ}

def para (a b d t : ZMod p) : V p := (1,t,a*t^2+b*t+d)
def hyper (a b d t : ZMod p) : V p := (t,1,a+b*t+d*t^2)

def Display (A B : Finset (XY p)) (O : XY p) (E : ZMod p → V p) : Prop :=
  ∃ F, Spans F ∧ Nonempty (Trace A O F mono) ∧ Nonempty (Trace B O F E)

def Model (P : Couple p) := Display P.A P.B P.O

variable [Fact p.Prime]

theorem rebase (w x y z l m n v u r : ZMod p) :
    ∃ l' m', ∀ t, shift r (raw w x y z l m n (v+u*t)) =
      raw (w+x*v) (x*u) (y+z*v-r*(w+x*v)) ((z-r*x)*u) l' m' (n*u^2) t := by
  refine ⟨l+m*v+n*v^2-2*r*(y+z*v)+r^2*(w+x*v),
    m*u+2*n*v*u-2*r*z*u+r^2*x*u,fun t => ?_⟩
  simp only [raw,shift,Prod.mk.injEq]
  exact ⟨by ring,by ring,by ring⟩

variable {A B : Finset (XY p)} {O : XY p} {w x y z l m n : ZMod p}

theorem flat (C : Axes A O) (D : Trace B O C.F (raw w 0 y z l m n))
    (nz : w*z - 0*y ≠ 0) (hn : n ≠ 0) :
    ∃ a b d : ZMod p, a ≠ 0 ∧ Display A B O (para a b d) := by
  rw [zero_mul,sub_zero] at nz
  have hw := left_ne_zero_of_mul nz
  have hz := right_ne_zero_of_mul nz
  let v := -y/z
  let u := w/z
  have hu : u ≠ 0 := div_ne_zero hw hz
  have zy : z*v = -y := mul_div_cancel₀ _ hz
  have zu : z*u = w := mul_div_cancel₀ _ hz
  obtain ⟨L,M,eq⟩ := rebase w 0 y z l m n v u 0
  refine ⟨n*u^2/w,M/w,L/w,div_ne_zero (mul_ne_zero hn (pow_ne_zero _ hu)) hw,
    shift 0 ∘ C.F,C.span.shifted _,C.curve.move_mono _,?_⟩
  apply D.move (v:=v) hu
  intro t
  refine ⟨w,hw,?_⟩
  rw [eq]
  simp only [zero_mul,add_zero,sub_zero,zy,zu,add_neg_cancel,raw,para,sm,Prod.mk.injEq]
  refine ⟨by ring,by ring,?_⟩
  field_simp
  ring

theorem crossing (C : Axes A O) (D : Trace B O C.F (raw w x y z l m n))
    (nz : w*z - x*y ≠ 0) (hn : n ≠ 0) (hx : x ≠ 0) :
    ∃ a b d : ZMod p, d ≠ 0 ∧ Display A B O (hyper a b d) := by
  let v := -w/x
  let r := z/x
  let c := y+z*v
  let u := c/x
  have xv : x*v = -w := mul_div_cancel₀ _ hx
  have rx : r*x = z := div_mul_cancel₀ _ hx
  have hc : c ≠ 0 := by
    intro e
    unfold c at e
    apply nz
    linear_combination z*xv - x*e
  have hu : u ≠ 0 := div_ne_zero hc hx
  have xu : x*u = c := mul_div_cancel₀ _ hx
  obtain ⟨L,M,eq⟩ := rebase w x y z l m n v u r
  refine ⟨L/c,M/c,n*u^2/c,div_ne_zero (mul_ne_zero hn (pow_ne_zero _ hu)) hc,
    shift r ∘ C.F,C.span.shifted _,C.curve.move_mono _,?_⟩
  apply D.move (v:=v) hu
  intro t
  refine ⟨c,hc,?_⟩
  rw [eq,xv,add_neg_cancel,rx,sub_self,zero_mul,mul_zero,sub_zero,xu]
  change raw 0 c c 0 L M (n*u^2) t = _
  simp only [raw,hyper,sm,Prod.mk.injEq]
  refine ⟨by ring,by ring,?_⟩
  field_simp

#print axioms flat
#print axioms crossing
end Torus.BinaryCases.Geo
