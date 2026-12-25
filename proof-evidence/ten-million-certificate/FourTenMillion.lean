import Target
import FourFinite00
import FourFinite01
import FourFinite02
import FourFinite03

namespace SunFourFinite

theorem four_cases_bounded (a b c n : ℕ)
    (h : (a,b,c) ∈ ([(1,2,4),(2,1,1),(6,1,1),(6,1,6)] : List (ℕ × ℕ × ℕ)))
    (hn : n ≤ 10000000) : Represents a b c n := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with h | h | h | h <;> rcases h with ⟨rfl,rfl,rfl⟩
  · exact case0 n hn
  · exact case1 n hn
  · exact case2 n hn
  · exact case3 n hn

private theorem scale {a b c n : ℕ} (h : Represents a b c n) (t : ℕ) :
    Represents a b c (t^4*n) := by
  obtain ⟨x,y,z,w,h⟩ := h
  refine ⟨t*x,t^2*y,t*z,t^2*w,?_⟩
  calc
    5*(t^4*n) = t^4*(5*n) := by ring
    _ = t^4*(5*(a*x^4+b*y^2)+c*z^4+w^2) := by rw [h]
    _ = 5*(a*(t*x)^4+b*(t^2*y)^2)+c*(t*z)^4+(t^2*w)^2 := by ring

theorem four_cases_and_fourth_power_multiples (a b c n t : ℕ)
    (h : (a,b,c) ∈ ([(1,2,4),(2,1,1),(6,1,1),(6,1,6)] : List (ℕ × ℕ × ℕ)))
    (hn : n ≤ 10000000) : Represents a b c (t^4*n) :=
  scale (four_cases_bounded a b c n h hn) t

end SunFourFinite

#print axioms SunFourFinite.four_cases_bounded
#print axioms SunFourFinite.four_cases_and_fourth_power_multiples
