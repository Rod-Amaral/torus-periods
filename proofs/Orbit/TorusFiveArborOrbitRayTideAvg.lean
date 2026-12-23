import TorusFiveArborOrbitRayTideSecond
namespace Torus.Duplex.Ridge.Tide
open Rivulet
open Finset Dawn
open scoped Classical Pointwise
noncomputable section
variable {K m n h k d q:ℕ} [Fact q.Prime]
local notation "F" => ZMod q

variable {f g h:G q} {x y z a b c e:ZMod q} {p r s:Pt q}

variable {S T:Finset (G q)} {u v:Pt q→ℤ}


variable {α:Type}

def avg (A:Finset α) (t:α→G q) (u:Pt q→ℤ) (p:Pt q):ℤ:=
  ∑x∈A,u (act (t x) p)

theorem avg_dot (A:Finset α) (t:α→G q) (u:Pt q→ℤ):
    dot (avg A t u) u=∑x∈A,corr u (t x):=by
  simp only [dot,avg,corr,sum_mul]
  exact sum_comm

theorem corr_div (u:Pt q→ℤ) (f g:G q):
    ∑p,u (act f p)*u (act g p)=corr u (f/g):=by
  have E:=action g (fun p=>u (act (f/g) p)*u p)
  simpa only [corr,div_eq_mul_inv,act_mul,cancel] using E

theorem avg_norm (A:Finset α) (t:α→G q) (u:Pt q→ℤ):
    norm (avg A t u)=∑x∈A,∑y∈A,corr u (t x/t y):=by
  simp only [norm,dot,avg,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  exact sum_congr rfl (fun y _=>by simpa only [mul_comm] using corr_div u (t x) (t y))

def off (S:Finset (G q)):Finset (G q×G q):=
  (S×ˢS).filter (fun t=>t.1≠t.2)
def quot (x:G q×G q):G q:=x.1/x.2
def derived (S:Finset (G q)):Finset (G q):=(off S).image quot

theorem off_eq (S:Finset (G q)) (u:Pt q→ℤ):
    norm (avg S id u)=dot (avg (off S) quot u) u+S.card*norm u:=by
  rw [avg_norm,avg_dot]
  have C:∑p∈off S,corr u (quot p)=
      ∑x∈S,∑y∈S,if x≠y then corr u (x/y) else 0:=by
    simp only [off,sum_filter,sum_product,quot]
  rw [C,←nsmul_eq_mul,←sum_const,←sum_add_distrib]
  apply sum_congr rfl
  intro x I
  have D:∑y∈S,(if y=x then norm u else 0)=norm u:=by simp [I]
  rw [←D,←sum_add_distrib]
  exact sum_congr rfl (fun y _=>by by_cases H:x=y <;> simp [H,Ne.symm,corr,norm,dot])

end
end Torus.Duplex.Ridge.Tide
