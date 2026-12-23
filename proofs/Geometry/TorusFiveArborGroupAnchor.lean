import TorusFiveArborGroupLift
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

/-- The projections onto the other primes may move, as long as
collinearity across three different groups is preserved. -/
def Invariant (r s:ℕ) (f:ι→κ→Point):Prop:=
  ∀i j l,i≠j → i≠l → j≠l → ∀u v w,Line r s (f i u) (f j v) (f l w) →
    ∀u' v' w',Line r s (f i u') (f j v') (f l w')

def Constant (r s:ℕ) (f:ι→κ→Point):Prop:=
  ∀i u v,(f i u).1≡(f i v).1 [ZMOD r] ∧ (f i u).2≡(f i v).2 [ZMOD s]

theorem Constant.invariant (K:Constant r s f):Invariant r s f:=by
  intro i j l _ _ _ u v w L u' v' w'
  exact line_congr (K i u u').1 (K i u u').2 (K j v v').1 (K j v v').2
    (K l w w').1 (K l w w').2 L

def Separated (p a D:ℕ) (g:ι→Point):Prop:=
  ∀i j,i≠j → Gap p a D (g i) (g j)

structure Ready (p a m D:ℕ) (f:ι→κ→Point) (c:ι→ℕ):Prop where
  bound:∀i,c i≤D
  group:∀i,Group p a m (c i) (f i)
  pick:∀i,∃u,∀j,i≠j → c i≤c j → ∃v, Gap p a (c j) (f i u) (f j v)

def Selected (p a:ℕ) (g:ι→Point) (c:ι→ℕ):Prop:=
  ∀i j,i≠j → c i≤c j → Gap p a (c j) (g i) (g j)

omit [Fact p.Prime] in
theorem Ready.choose (E:Ready p a m D f c) (am:a<m):
    ∃σ:ι→κ,Selected p a (fun i=>f i (σ i)) c:=by
  choose σ S using E.pick
  refine ⟨σ,?_⟩
  intro i j ij Q
  obtain ⟨v,V⟩:=S i j ij Q
  exact (E.group j).replace am V (σ j)

omit [Fact p.Prime] in
theorem Selected.separated (E:Selected p a g c) (b:∀i,c i≤D):Separated p a D g:=by
  intro i j ij
  rcases le_total (c i) (c j) with L|L
  · exact (E i j ij L).up (b j)
  exact (E j i ij.symm L).symm.up (b i)

variable {σ:ι→κ}
theorem fixed (co:(r*s).Coprime p)
    (H:Cap (r*p^m) (s*p^n) (Function.uncurry f))
    (I:Invariant r s f) (E:Ready p a m D f c) (am:a<m)
    (S:Selected p a (fun i=>f i (σ i)) c)
    (ij:i≠j) (il:i≠l) (jl:j≠l) (L:c i≤c j) (M:c i≤c l):
    ¬Line (r*p^a) (s*p^(a+D)) (f i (σ i)) (f j (σ j)) (f l (σ l)):=by
  intro Q
  obtain ⟨Z,t,b,U,V,A,B,C,G⟩:=(Torus.split ((co.pow_right a).mul_right
    (co.pow_right (a+D))) _ _ _).mp Q
  simp only [Int.natCast_pow] at A B C G
  obtain ⟨v,u₁,P₁,Q₁⟩:=(E.group j).lift am.le (S _ _ ij L) A
    (B.of_dvd (pow_dvd_pow _ (Nat.add_le_add_left (E.bound j) a))) n
  obtain ⟨w,u₂,P₂,Q₂⟩:=(E.group l).lift am.le (S _ _ il M) C
    (G.of_dvd (pow_dvd_pow _ (Nat.add_le_add_left (E.bound l) a))) n
  apply H (i,σ i) (j,v) (l,w) (fun h=>ij (congrArg Prod.fst h))
    (fun h=>il (congrArg Prod.fst h)) (fun h=>jl (congrArg Prod.fst h))
  apply (Torus.split ((co.pow_right m).mul_right (co.pow_right n)) _ _ _).mpr
  exact ⟨I i j l ij il jl _ _ _ Z _ _ _,u₁,u₂,U,V,by rwa [Nat.cast_pow],
    by rwa [Nat.cast_pow],by rwa [Nat.cast_pow],by rwa [Nat.cast_pow]⟩

#print axioms fixed

end Torus.Compression
