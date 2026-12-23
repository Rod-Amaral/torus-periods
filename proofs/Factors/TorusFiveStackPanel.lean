import TorusFiveStackWall
namespace Torus.Strips
open Finset
open scoped Classical
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p

structure Panel (q p : ℕ) (f : I→Point) where
  u : ZMod q
  z : ZMod p
  tag : ZMod q → ZMod p
  key : ZMod q → ZMod p → I
  x : ∀ i r, col q (f (key i r))=i
  y : ∀ i r, low q (f (key i r))=u
  r : ∀ i v, col p (f (key i v))=v
  val : ∀ i v, low p (f (key i v))=tag i

variable (S : Panel q p f)

def Panel.pick (t c : P) (x : Q) := S.key x (c+t*(S.tag x-S.z))
def Panel.value (t c : P) (x : Q) := high q (f (S.pick t c x))

omit [Fact q.Prime] [Fintype I] in
theorem Panel.fixed_line (t c : P) (x : Q) : shear t (f (S.pick t c x))=c-t*S.z := by
  rw [shear,Panel.pick,S.r,S.val]
  ring

omit [Fact q.Prime] [Fintype I] in
theorem Panel.injective (t c : P) : Function.Injective (S.pick t c) := by
  intro x y he
  simpa only [Panel.pick,S.x] using congrArg (fun i => col q (f i)) he

theorem Panel.quad (h : Grid q p f) (t c : P) :
    ∃ a b d : Q, ∀ x, S.value t c x=a*x^2+b*x+d := by
  have arc : Arc (Parabola.graph (S.value t c)) := by
    intro x hx y hy z hz xy xz yz de
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    obtain ⟨k,_,rfl⟩ := mem_image.mp hz
    have inj := S.injective t c
    have eq (b) : cell q (f (S.pick t c b))=Parabola.pt (S.value t c) b :=
      Prod.ext (S.x _ _) rfl
    apply h.avoid (S.pick t c i) (S.pick t c j) (S.pick t c k)
      (inj.ne (fun e => xy (by rw [e]))) (inj.ne (fun e => xz (by rw [e])))
      (inj.ne (fun e => yz (by rw [e])))
    · apply restore ((S.y _ _).trans (S.y _ _).symm) ((S.y _ _).trans (S.y _ _).symm)
      simp only [Panel.pick] at eq
      rw [eq,eq,eq]
      exact de
    exact through ((S.fixed_line t c j).trans (S.fixed_line t c i).symm)
      ((S.fixed_line t c k).trans (S.fixed_line t c i).symm)
  obtain ⟨a,b,d,_,eq⟩ := Parabola.quadratic h.left arc
  exact ⟨a,b,d,eq⟩

theorem Panel.sum_quad (h : Grid q p f) (c : P) :
    ∃ a b d : Q, ∀ x, ∑ t:P, S.value t c x=a*x^2+b*x+d := by
  choose a b d e using fun t => S.quad h t c
  refine ⟨∑ t,a t,∑ t,b t,∑ t,d t,?_⟩
  intro x
  simp only [e,sum_add_distrib,Finset.sum_mul]

def Panel.out := univ.filter (fun i => S.tag i≠S.z)

omit [Fintype I] in
theorem Panel.other {x : Q} (hx : x∈S.out) (c : P) :
    ∑ t:P, S.value t c x = ∑ r:P, high q (f (S.key x r)) := by
  have ne := sub_ne_zero.mpr (mem_filter.mp hx).2
  have inj : Function.Injective (fun t:P => c+t*(S.tag x-S.z)) :=
    fun _ _ e => mul_right_cancel₀ ne (add_left_cancel e)
  exact sum_bij (fun t _ => c+t*(S.tag x-S.z)) (fun _ _ => mem_univ _)
    (fun _ _ _ _ e => inj e) (fun u _ => by
      obtain ⟨t,ht⟩ := Finite.surjective_of_injective inj u
      exact ⟨_,mem_univ t,ht⟩) (fun _ _ => rfl)

theorem Panel.equal (h : Grid q p f) (many : 2<S.out.card) (c d : P) (x : Q) :
    ∑ t:P, S.value t c x = ∑ t:P, S.value t d x := by
  obtain ⟨a,b,k,e⟩ := S.sum_quad h c
  obtain ⟨u,v,w,g⟩ := S.sum_quad h d
  have zero (i) (hi : i∈S.out) : (a-u)*i^2+(b-v)*i+(k-w)=0 := by
    have same := (S.other hi c).trans (S.other hi d).symm
    linear_combination same - e i + g i
  obtain ⟨ea,eb,ek⟩ := Paired.eq_quad many zero
  rw [e,g,sub_eq_zero.mp ea,sub_eq_zero.mp eb,sub_eq_zero.mp ek]

theorem Panel.freeze (h : Grid q p f) (ne : q≠p) (many : 2<S.out.card)
    {i : Q} (hi : S.tag i=S.z) (c : P) :
    high q (f (S.key i c))=high q (f (S.key i 0)) := by
  have nz : (p:Q)≠0 := mt (ZMod.natCast_eq_zero_iff p q).mp
    (fun d => ne ((Nat.prime_dvd_prime_iff_eq (Tree.prime q) (Tree.prime p)).mp d))
  apply mul_left_cancel₀ nz
  simpa only [Panel.value,Panel.pick,hi,sub_self,mul_zero,add_zero,sum_const,card_univ,
    ZMod.card,nsmul_eq_mul] using S.equal h many c 0 i

#print axioms Panel.freeze
end Torus.Strips
